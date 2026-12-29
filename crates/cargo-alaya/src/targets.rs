//! Cargo chooses the root units. rustc identifies the invocations that
//! correspond to those units, including ordinary and test builds of a library.
use crate::{
    Check,
    session::{Session, cargo, output, read},
    sources, validation,
};
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_interface::interface::{Compiler, Config};
use rustc_middle::ty::TyCtxt;
use rustc_span::Symbol;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    env, fs,
    hash::{DefaultHasher, Hash, Hasher},
    io::{self, BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Command, ExitCode, Stdio},
};

const WRAPPER: &str = "ALAYA_REPORT_DIR";

#[derive(Deserialize)]
struct Graph {
    version: u32,
    roots: Vec<usize>,
    units: Vec<Unit>,
}

#[derive(Deserialize)]
struct Unit {
    pkg_id: String,
    target: Value,
    profile: Value,
    mode: String,
    platform: Option<String>,
    features: Vec<String>,
}

// A library and its test harness share a source path, as can two binaries.
// Never key by Cargo's display name or the list of input files alone.
fn marker(path: &Path, name: &str, test: bool, platform: Option<&str>) -> String {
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode<'a> {
    Inspect,
    Extract,
    Check,
    Module(&'a str),
}

impl Session {
    pub fn reports(&self, args: &[String], mode: Mode<'_>) -> Check<Vec<Value>> {
        if args
            .iter()
            .any(|s| matches!(s.as_str(), "--unit-graph" | "--"))
        {
            return Err("expected Cargo check options, see `cargo alaya --help`".into());
        }
        // Request a plan only. In this nightly the check graph calls both
        // the ordinary build and its test harness 'check'. The build graph
        // distinguishes them and resolves the same package/target flags.
        let graph: Graph = serde_json::from_str(&output(
            cargo()
                .args(["build", "-Zunstable-options", "--unit-graph"])
                .args(args),
        )?)
        .map_err(|e| format!("invalid Cargo unit graph: {e}"))?;
        if graph.version != 1 {
            return Err(format!("unsupported Cargo unit graph {}", graph.version));
        }

        // Re-run the same Cargo selection only for additional workspace
        // functions or proof modules referenced outside the initial roots.
        // Keep feature resolution, target and profile fixed. Each pass
        // replaces every report, so linking never mixes compilations.
        let mut requested = BTreeMap::<usize, BTreeSet<String>>::new();
        loop {
            let reports = self.collect_units(args, mode, &graph, &requested)?;
            let focus = match mode {
                Mode::Check => None,
                Mode::Module(path) => Some(path),
                _ => return Ok(reports),
            };
            let missing = crate::link::missing_crates(&reports);
            let proofs = crate::library::proof_crates(self, &reports, focus)?;
            let mut changed = false;
            for (i, unit) in graph.units.iter().enumerate() {
                if unit.mode != "build"
                    || unit.target["kind"][0] != "lib"
                    || !self.packages.contains_key(&unit.pkg_id)
                    || graph.roots.contains(&i)
                {
                    continue;
                }
                let name = unit.target["name"]
                    .as_str()
                    .unwrap_or_default()
                    .replace('-', "_");
                if proofs.contains(&name) && !requested.contains_key(&i) {
                    requested.insert(i, BTreeSet::new());
                    changed = true;
                }
                if let Some(ids) = missing.get(name.as_str()) {
                    let set = requested.entry(i).or_default();
                    for id in ids {
                        changed |= set.insert((*id).to_owned());
                    }
                }
            }
            if !changed {
                return Ok(reports);
            }
        }
    }

    fn collect_units(
        &self,
        args: &[String],
        mode: Mode<'_>,
        graph: &Graph,
        requested: &BTreeMap<usize, BTreeSet<String>>,
    ) -> Check<Vec<Value>> {
        let dir = self
            .scratch
            .join(format!("units-{}", self.invocation.get()));
        self.invocation.set(self.invocation.get() + 1);
        fs::create_dir(&dir).map_err(|e| e.to_string())?;
        let mut check = cargo();
        check
            .arg("check")
            .args(args)
            .env(
                "RUSTC_WORKSPACE_WRAPPER",
                env::current_exe().map_err(|e| e.to_string())?,
            )
            .env(WRAPPER, &dir);
        let mut selected = Vec::new();
        let mut keys = HashSet::new();
        for &i in graph.roots.iter().chain(requested.keys()) {
            let functions = requested.get(&i);
            let dependency = functions.is_some();
            let unit = graph.units.get(i).ok_or("invalid Cargo root unit")?;
            let src = unit.target["src_path"]
                .as_str()
                .ok_or("missing Cargo source path")?;
            let name = unit.target["name"]
                .as_str()
                .ok_or("missing Cargo target name")?
                .replace('-', "_");
            // cargo check --profile test turns all selected roots into
            // test units, even for an explicit --lib or --example.
            let test_profile = !dependency && unit.profile["name"] == "test";
            let test = match unit.mode.as_str() {
                "build" => test_profile,
                "test" | "bench" => true,
                mode => return Err(format!("unexpected Cargo target mode {mode}")),
            };
            let key = marker(Path::new(src), &name, test, unit.platform.as_deref());
            if !keys.insert(key.clone()) {
                if test_profile {
                    continue;
                }
                return Err(format!(
                    "indistinguishable Cargo targets for {src} ({name})"
                ));
            }
            let package = self
                .packages
                .get(&unit.pkg_id)
                .ok_or_else(|| format!("unknown Cargo package {}", unit.pkg_id))?;
            // Reviewed program extractors run only when explicitly requested.
            // Daily proof checks never depend on frozen workspace inputs.
            let adapter = (|| {
                if matches!(mode, Mode::Check | Mode::Module(_)) {
                    return None;
                }
                let config = &package.adapters;
                match unit.target["kind"][0].as_str()? {
                    "lib" => config["lib"].as_str(),
                    "bin" => config["bin"][unit.target["name"].as_str()?].as_str(),
                    _ => None,
                }
            })();
            let none = BTreeSet::new();
            let functions = if matches!(mode, Mode::Module(_)) {
                Some(&none)
            } else {
                functions
            };
            check.env(
                &key,
                json!({"dir":dir,"adapter":adapter,"functions":functions}).to_string(),
            );
            selected.push((unit, package, name, test, dependency, dir.join(key)));
        }
        // Reserve inspect's stdout for its own JSON. For check, preserve
        // Cargo messages, but only finish the build after Lean has run.
        if mode == Mode::Inspect {
            let out = check
                .stderr(Stdio::inherit())
                .output()
                .map_err(|e| e.to_string())?;
            if !out.status.success() {
                return Err(format!(
                    "Rust compilation or compiler binding failed\n{}",
                    String::from_utf8_lossy(&out.stdout)
                ));
            }
        } else if self.json {
            stream_messages(&mut check, !requested.is_empty())?;
        } else if !check.status().map_err(|e| e.to_string())?.success() {
            return Err("Rust compilation or compiler binding failed".into());
        }
        let mut reports = Vec::new();
        for (unit, package, name, test, dependency, file) in selected {
            let mut report = read(&file).map_err(|e| {
                format!(
                    "missing rustc report for {} ({name}, test={test}): {e}",
                    unit.pkg_id
                )
            })?;
            if report["crate"] != name || report["test"] != test {
                return Err(format!("rustc target differs from Cargo plan for {name}"));
            }
            report["package_id"] = json!(unit.pkg_id);
            if dependency {
                report["dependency"] = Value::Bool(true);
            }
            report["manifest_path"] = json!(package.manifest);
            report["target"] = unit.target.clone();
            report["platform"] = json!(unit.platform);
            report["profile"] = unit.profile["name"].clone();
            report["features"] = json!(unit.features);
            reports.push(report);
        }
        Ok(reports)
    }

    /// Internal evidence builders require one specific target.
    pub fn inspect(&self, args: &[&str]) -> Check<Value> {
        let mut args: Vec<_> = args.iter().map(|s| s.to_string()).collect();
        args.extend(["--quiet".into(), "--locked".into()]);
        let reports = self.reports(&args, Mode::Inspect)?;
        let [report] = reports
            .try_into()
            .map_err(|_| "expected one Cargo target")?;
        Ok(report)
    }
}

fn stream_messages(command: &mut Command, additional: bool) -> Check<()> {
    let mut child = command
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| e.to_string())?;
    let input = BufReader::new(child.stdout.take().unwrap());
    let mut out = io::stdout().lock();
    for line in input.lines() {
        let line = line.map_err(|e| e.to_string())?;
        let message: Value =
            serde_json::from_str(&line).map_err(|e| format!("invalid Cargo JSON: {e}"))?;
        // Extra passes use the same Cargo graph. Do not emit duplicate
        // compiler-artifacts, build scripts or cached warnings to tools.
        if additional
            && !(message["reason"] == "compiler-message" && message["message"]["level"] == "error")
        {
            continue;
        }
        if message["reason"] != "build-finished" {
            writeln!(out, "{line}").map_err(|e| e.to_string())?;
        }
    }
    if !child.wait().map_err(|e| e.to_string())?.success() {
        return Err("Rust compilation or compiler binding failed".into());
    }
    Ok(())
}

#[derive(Deserialize)]
struct Request {
    dir: PathBuf,
    adapter: Option<String>,
    functions: Option<BTreeSet<String>>,
}

struct Collect {
    adapter: Option<String>,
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
            self.adapter = request.adapter;
            self.functions = request.functions;
            // Frozen validation adapters still inspect optimized MIR.
            if !self.functions.as_ref().is_some_and(BTreeSet::is_empty) {
                crate::rust::borrowck::install(config);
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
            sources(tcx, &mut report)?;
            if let Some(adapter) = &self.adapter {
                report["adapter"] = json!(adapter);
            }
            report["declarations"] = Value::Array(crate::declarations::collect(tcx));
            crate::verification::collect(tcx, &mut report, self.functions.as_ref())?;
            if self.adapter.is_some() {
                validation::collect(tcx, self.adapter.as_deref(), &mut report)?;
            }
            crate::session::write(file, &report)
        })();
        if let Err(msg) = result {
            tcx.dcx().err(format!("Alaya: {msg}"));
            return Compilation::Stop;
        }
        Compilation::Continue
    }
}

pub(crate) fn wrapper() -> Option<Check<ExitCode>> {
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
        dir,
        platform,
        report: None,
        functions: None,
        adapter: None,
        test: false,
    };
    Some(Ok(rustc_driver::catch_with_exit_code(|| {
        rustc_driver::compiler_entrypoint(&args, &mut driver)
    })))
}
