//! Dispatch rustc probes unchanged and collect facts for selected Cargo units.
use crate::{Check, hir::sources};
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_interface::interface::{Compiler, Config};
use rustc_middle::ty::TyCtxt;
use rustc_span::Symbol;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::BTreeSet,
    env,
    hash::{DefaultHasher, Hash, Hasher},
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

pub const WRAPPER: &str = "ALAYA_REPORT_DIR";
type Observe = for<'tcx> fn(TyCtxt<'tcx>, &mut Value) -> Check<()>;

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

#[derive(Deserialize)]
struct Request {
    dir: PathBuf,
    functions: Option<BTreeSet<String>>,
}

struct Collect {
    observe: Option<Observe>,
    functions: Option<BTreeSet<String>>,
    dir: PathBuf,
    platform: Option<String>,
    report: Option<PathBuf>,
    test: bool,
}

impl Callbacks for Collect {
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
            .and_then(|s| serde_json::from_str::<Request>(s).ok())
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
            let mut report = json!({"crate":krate, "test":self.test});
            // This is the manifest Cargo used, even for a nonstandard lib.path
            // or a local dependency belonging to another workspace.
            report["manifest_path"] = json!(env::var_os("CARGO_MANIFEST_PATH").map(PathBuf::from));
            sources(tcx, &mut report)?;
            report["declarations"] = Value::Array(crate::declarations::collect(tcx));
            crate::extraction::collect(tcx, &mut report, self.functions.as_ref())?;
            if let Some(observe) = self.observe {
                observe(tcx, &mut report)?;
            }
            let bytes = serde_json::to_vec(&report).map_err(|e| e.to_string())?;
            std::fs::write(file, bytes).map_err(|e| format!("{}: {e}", file.display()))
        })();
        if let Err(msg) = result {
            tcx.dcx().err(format!("Alaya: {msg}"));
            return Compilation::Stop;
        }
        Compilation::Continue
    }
}

/// An optional typed observer runs inside the embedding executable's
/// wrapper. The public plugin always uses the standard reports.
pub fn wrapper(observe: Option<Observe>) -> Option<Check<ExitCode>> {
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
