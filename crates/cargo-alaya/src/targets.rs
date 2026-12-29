//! Cargo chooses the root units. rustc identifies the invocations that
//! correspond to those units, including ordinary and test builds of a library.
use crate::{
    Check,
    session::{Session, cargo, output, read},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet, HashSet},
    env, fs,
    io::{self, BufRead, BufReader, Write},
    path::Path,
    process::{Command, Stdio},
};
use svr_rustc::{WRAPPER, marker};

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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode<'a> {
    Inspect,
    Check,
    Module(&'a str),
}

impl Session {
    pub(crate) fn reports(&self, args: &[String], mode: Mode<'_>) -> Check<Vec<Value>> {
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

        // Re-run the same Cargo selection only for additional local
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
                    || !unit.pkg_id.starts_with("path+")
                        && !self.packages.contains_key(&unit.pkg_id)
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
        let wrapper = env::current_exe().map_err(|e| e.to_string())?;
        check.arg("check").args(args).env(WRAPPER, &dir);
        if requested
            .keys()
            .any(|&i| !self.packages.contains_key(&graph.units[i].pkg_id))
        {
            // A workspace wrapper never sees path dependencies outside its
            // workspace. Use a separate build cache for this pass. Otherwise a
            // warm plain cargo check could omit a dependency's first report.
            check
                .env("RUSTC_WRAPPER", wrapper)
                .env("RUSTC_WORKSPACE_WRAPPER", "")
                .env(
                    "CARGO_BUILD_BUILD_DIR",
                    self.scratch.parent().unwrap().join("dependencies"),
                );
        } else {
            check.env("RUSTC_WORKSPACE_WRAPPER", wrapper);
        }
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
            let package = self.packages.get(&unit.pkg_id);
            if package.is_none() && !dependency {
                return Err(format!("unknown Cargo root {}", unit.pkg_id));
            }
            let none = BTreeSet::new();
            let functions = if matches!(mode, Mode::Module(_)) {
                Some(&none)
            } else {
                functions
            };
            check.env(&key, json!({"dir":dir,"functions":functions}).to_string());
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
            if let Some(package) = package {
                report["manifest_path"] = json!(package.manifest);
            } else if !report["manifest_path"].is_string() {
                return Err(format!("missing Cargo manifest for {}", unit.pkg_id));
            }
            report["target"] = unit.target.clone();
            report["platform"] = json!(unit.platform);
            report["profile"] = unit.profile["name"].clone();
            report["features"] = json!(unit.features);
            reports.push(report);
        }
        Ok(reports)
    }

    /// Return reports for the requested Cargo units without proof search.
    pub fn inspect(&self, args: &[String]) -> Check<Vec<Value>> {
        self.reports(args, Mode::Inspect)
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
