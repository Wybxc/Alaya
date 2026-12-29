//! Dispatch rustc probes unchanged and collect facts for selected Cargo units.
use crate::Check;
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_interface::interface::{Compiler, Config};
use rustc_middle::ty::TyCtxt;
use rustc_span::Symbol;
use serde::Serialize;
use std::{
    collections::BTreeSet,
    env,
    hash::{DefaultHasher, Hash, Hasher},
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};
use svr_ir::extraction::{DefinitionId, ExtractionRequest};

pub const WRAPPER: &str = "ALAYA_REPORT_DIR";
pub type Observe<T> = for<'tcx> fn(TyCtxt<'tcx>) -> Check<T>;

pub fn observation_path(report: &Path) -> PathBuf {
    report.with_extension("observation.json")
}

fn write(path: &Path, value: &impl Serialize) -> Check<()> {
    let bytes = serde_json::to_vec(value).map_err(|e| e.to_string())?;
    std::fs::write(path, bytes).map_err(|e| format!("{}: {e}", path.display()))
}

// A library and its test harness share a source path, as can two binaries.
// Never key by Cargo's display name or the list of input files alone.
pub fn marker(path: &Path, name: &str, test: bool, platform: Option<&str>) -> String {
    let mut hash = DefaultHasher::new();
    (
        path.canonicalize().as_deref().unwrap_or(path),
        name,
        test,
        platform,
    )
        .hash(&mut hash);
    format!("ALAYA_UNIT_{:016X}", hash.finish())
}

struct Collect<T> {
    observe: Option<Observe<T>>,
    functions: Option<BTreeSet<DefinitionId>>,
    dir: PathBuf,
    platform: Option<String>,
    report: Option<PathBuf>,
    test: bool,
}

impl<T: Serialize> Callbacks for Collect<T> {
    fn config(&mut self, config: &mut Config) {
        let (Some(src), Some(name)) = (config.input.opt_path(), config.opts.crate_name.as_deref())
        else {
            return;
        };
        // A harness=false test receives --cfg test instead of --test.
        self.test = config.opts.test || config.crate_cfg.iter().any(|s| s == "test");
        let key = marker(src, name, self.test, self.platform.as_deref());
        let value = env::var(&key).ok();
        if let Some(request) = value
            .as_deref()
            .and_then(|s| serde_json::from_str::<ExtractionRequest>(s).ok())
            && request.dir == self.dir
        {
            self.report = Some(self.dir.join(&key));
            self.functions = request.functions;
            if !self.functions.as_ref().is_some_and(BTreeSet::is_empty) {
                crate::borrowck::install(config);
            }
            config.opts.unstable_opts.mir_opt_level = Some(0);
        }
        // The new directory makes a selected target dirty even on a warm
        // Cargo cache. Record absence too, so a dependency can become a
        // selected root next time. Registry dependencies keep their cache.
        config.track_state = Some(Box::new(move |sess| {
            sess.env_depinfo
                .borrow_mut()
                .insert((Symbol::intern(&key), value.as_deref().map(Symbol::intern)));
        }));
    }

    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let Some(file) = &self.report else {
            return Compilation::Continue;
        };
        let result = (|| -> Check<()> {
            let krate = tcx.crate_name(LOCAL_CRATE).to_string();
            let manifest =
                env::var_os("CARGO_MANIFEST_PATH").ok_or("missing Cargo manifest path")?;
            let report = crate::extraction::collect(
                tcx,
                krate,
                self.test,
                PathBuf::from(manifest),
                self.functions.as_ref(),
            )?;
            write(file, &report)?;
            if let Some(observe) = self.observe {
                write(&observation_path(file), &observe(tcx)?)?;
            }
            Ok(())
        })();
        if let Err(msg) = result {
            tcx.dcx().err(format!("Alaya: {msg}"));
            return Compilation::Stop;
        }
        Compilation::Continue
    }
}

pub fn wrapper() -> Option<Check<ExitCode>> {
    run::<()>(None)
}

/// An embedding tool may request a separate observation for each selected
/// Cargo unit. Its callback receives no access to the extraction report.
pub fn wrapper_with_observer<T: Serialize>(observe: Observe<T>) -> Option<Check<ExitCode>> {
    run(Some(observe))
}

fn run<T: Serialize>(observe: Option<Observe<T>>) -> Option<Check<ExitCode>> {
    let dir = PathBuf::from(env::var_os(WRAPPER)?);
    // Cargo passes the rustc executable first. Leave probes, build scripts
    // and host executables entirely to rustc.
    let args: Vec<_> = env::args().skip(1).collect();
    if !args.iter().any(|a| {
        a.strip_prefix("--emit=").is_some_and(|list| {
            list.split(',').any(|s| s == "metadata") && !list.split(',').any(|s| s == "link")
        })
    }) {
        return Some(
            Command::new(&args[0])
                .args(&args[1..])
                .status()
                .map(|s| ExitCode::from(s.code().unwrap_or(1) as u8))
                .map_err(|e| e.to_string()),
        );
    }
    let platform = args
        .windows(2)
        .find(|w| w[0] == "--target")
        .map(|w| w[1].clone());
    let mut driver = Collect {
        observe,
        dir,
        platform,
        report: None,
        functions: None,
        test: false,
    };
    Some(Ok(rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(&args, &mut driver)
    })))
}
