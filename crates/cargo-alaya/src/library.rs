//! A host interpretation comes from the selected Cargo package. Its Lean
//! executable implements the same catalog, plan, and replay protocol as
//! the standard library, with no case registry in the driver.
use crate::{
    Check,
    archive::{Archive, Import, Origin, Outputs, Publication, destination},
    diagnostics::{ProofLocation, ProofLocations, imported},
    session::{Session, cargo, output, write},
    verify::{Source, candidate, lake},
};
use alaya::language::{Book, DefaultSolver, Evidence, Interface, Profile, Requests};
use serde::Deserialize;
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    env,
    path::{Path, PathBuf},
    process::Command,
};
use svr_ir::contract::Application;

/// A local solver shares the selected package's features. A separate
/// workspace tool owns its dependencies and selects its own features.
#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Solver {
    Local(String),
    Tool { package: String, bin: String },
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Module {
    profile: Option<String>,
    without: Vec<String>,
    imports: BTreeMap<String, Import>,
}

#[derive(Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Logic {
    lake: Option<PathBuf>,
    checker: Option<String>,
    profile: Option<String>,
    solver: Option<Solver>,
    imports: BTreeMap<String, Import>,
    modules: BTreeMap<String, Module>,
}

fn home() -> PathBuf {
    env::var_os("ALAYA_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .ancestors()
                .nth(2)
                .unwrap()
                .into()
        })
}

#[derive(PartialOrd, Ord, PartialEq, Eq, Clone)]
struct Host {
    root: PathBuf,
    tool: String,
}

impl Host {
    fn command(&self, flags: &[String]) -> Command {
        let mut cmd = lake(&self.root);
        cmd.arg("env")
            .arg(self.root.join(".lake/build/bin").join(&self.tool))
            .args(flags);
        cmd
    }
}

struct Settings {
    dependency: bool,
    host: Host,
    flags: Vec<String>,
    without: Vec<String>,
    imports: BTreeMap<String, Origin>,
    solver: Option<Solver>,
    dest: PathBuf,
}

impl Logic {
    fn package<'a>(session: &Session, report: &'a Value) -> Check<(&'a Path, Host, Self)> {
        let id = report["package_id"].as_str().ok_or("missing package ID")?;
        let manifest = Path::new(
            report["manifest_path"]
                .as_str()
                .ok_or("missing package manifest")?,
        );
        let dir = manifest.parent().ok_or("invalid package manifest")?;
        let metadata = session.logic(id, manifest)?;
        let mut config = if metadata.is_null() {
            Logic::default()
        } else {
            serde_json::from_value::<Logic>(metadata).map_err(|e| {
                format!(
                    "{}: invalid Alaya logic configuration: {e}",
                    manifest.display()
                )
            })?
        };
        let host = match (config.lake.take(), config.checker.clone()) {
            (None, None) => Host {
                root: home(),
                tool: "alaya-proof".into(),
            },
            (root, Some(tool))
                if !tool.is_empty()
                    && !tool.starts_with('-')
                    && tool
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || "_-".contains(c)) =>
            {
                Host {
                    root: dir
                        .join(root.unwrap_or_default())
                        .canonicalize()
                        .map_err(|e| format!("{}: Lake project: {e}", manifest.display()))?,
                    tool,
                }
            }
            _ => {
                return Err(
                    "expected a Lake executable name in package.metadata.alaya.logic.checker"
                        .into(),
                );
            }
        };
        Ok((dir, host, config))
    }

    fn flags(&self, profile: Option<String>) -> Vec<String> {
        match profile.or_else(|| self.profile.clone()) {
            None => vec![],
            Some(key) => vec!["--profile".into(), key],
        }
    }
}

impl Settings {
    fn resolve(session: &Session, report: &Value, src: &Source, dependency: bool) -> Check<Self> {
        let (dir, host, mut config) = Logic::package(session, report)?;
        let (krate, path) = src.path().split_once("::").ok_or("missing module owner")?;
        let module = config.modules.remove(path).unwrap_or_default();
        let mut flags = config.flags(module.profile);
        for name in &module.without {
            flags.extend(["--without".into(), name.clone()]);
        }
        let mut imports = BTreeMap::new();
        for (name, spec) in config.imports.into_iter().chain(module.imports) {
            let file = spec.resolve(session, dir, &name)?;
            if imports.insert(name.clone(), file).is_some() {
                return Err(format!("duplicate import {name}"));
            }
        }
        Ok(Self {
            dependency,
            host,
            flags,
            imports,
            solver: config.solver,
            without: module.without,
            dest: destination(&session.artifacts(), krate, path)?,
        })
    }

    fn dependencies(&self) -> impl Iterator<Item = &PathBuf> {
        self.imports.values().filter_map(|i| match i {
            Origin::Workspace(path) => Some(path),
            Origin::File(_) => None,
        })
    }
}

/// Follow only named imports reachable from a root proof or a typed
/// application. Each Cargo pass can reveal more books and their imports.
/// A Rust path identifies a candidate. Actual linking still requires the
/// exact active module and an unambiguous Cargo configuration.
pub(crate) fn proof_crates(
    session: &Session,
    reports: &[Value],
    focus: Option<&str>,
) -> Check<BTreeSet<String>> {
    let mut available = BTreeMap::<&str, Vec<&Value>>::new();
    let mut pending = BTreeSet::new();
    for report in reports {
        for book in report["books"].as_array().into_iter().flatten() {
            let path = book["item"]
                .as_str()
                .and_then(|n| n.strip_suffix("::BOOK"))
                .ok_or("invalid proof module path")?;
            if report["dependency"] != true && focus.is_none_or(|p| candidate(path, p)) {
                pending.insert(path.to_owned());
            }
            available.entry(path).or_default().push(report);
        }
        for function in report["functions"].as_array().into_iter().flatten() {
            for item in function["using"].as_array().into_iter().flatten() {
                // Discover the module before its profile is loaded. The
                // linker resolves the associated instance with that profile.
                let Application(owner, ..) =
                    Application::<serde::de::IgnoredAny>::deserialize(item)
                        .map_err(|e| format!("invalid theorem application: {e}"))?;
                pending.insert(owner);
            }
        }
    }
    let mut missing = BTreeSet::new();
    let mut seen = BTreeSet::new();
    while let Some(path) = pending.pop_first() {
        if !seen.insert(path.clone()) {
            continue;
        }
        let (owner, module) = path.split_once("::").ok_or("missing module owner")?;
        let Some(units) = available.get(path.as_str()) else {
            missing.insert(owner.to_owned());
            continue;
        };
        for report in units {
            let (_, _, config) = Logic::package(session, report)?;
            let extra = config
                .modules
                .get(module)
                .into_iter()
                .flat_map(|m| &m.imports);
            for (name, spec) in config.imports.iter().chain(extra) {
                if let Import::Target { krate, module } = spec {
                    pending.insert(format!("{krate}::{}", module.as_ref().unwrap_or(name)));
                }
            }
        }
    }
    Ok(missing)
}

/// An opt-in Cargo binary may propose evidence. Archive inputs cannot
/// select it, and even a custom solver's entire result is checked again.
fn solve(
    session: &Session,
    report: &Value,
    solver: Option<&Solver>,
    data: &str,
) -> Check<Evidence> {
    let jobs = Requests::decode(data)?;
    let Some(solver) = solver else {
        return jobs.solve(&DefaultSolver);
    };
    let file = session.scratch.join("requests.json");
    std::fs::write(&file, data).map_err(|e| e.to_string())?;
    let mut cmd = cargo();
    cmd.current_dir(&session.root)
        .args(["run", "--quiet", "--offline", "--manifest-path"])
        .arg(report["manifest_path"].as_str().unwrap());
    let bin = match solver {
        Solver::Local(bin) => {
            cmd.arg("--no-default-features");
            let features: Vec<String> =
                serde_json::from_value(report["features"].clone()).map_err(|e| e.to_string())?;
            if !features.is_empty() {
                cmd.args(["--features", &features.join(",")]);
            }
            bin
        }
        Solver::Tool { package, bin } => {
            cmd.args(["--package", package]);
            bin
        }
    };
    cmd.args(["--bin", bin]);
    let text = output(cmd.args(["--", "solve"]).arg(file))?;
    serde_json::from_str(&text).map_err(|e| format!("invalid evidence from {bin}: {e}"))
}

pub(crate) struct Libraries {
    built: BTreeSet<Host>,
    catalogs: BTreeMap<(Host, Vec<String>), Profile>,
    pub outputs: Outputs,
    pub build: bool,
    no_search: bool,
}

impl Libraries {
    pub fn new(build: bool, no_search: bool) -> Self {
        Self {
            built: BTreeSet::new(),
            catalogs: BTreeMap::new(),
            outputs: Outputs::default(),
            build,
            no_search,
        }
    }

    fn prepare(&mut self, host: &Host) -> Check<()> {
        if !self.built.contains(host) {
            output(lake(&host.root).args(["build", &host.tool]))?;
            self.built.insert(host.clone());
        }
        Ok(())
    }

    pub fn check_program(
        &mut self,
        session: &Session,
        report: &Value,
        file: &Path,
        hints: Option<&Path>,
    ) -> Check<String> {
        let (_, host, config) = Logic::package(session, report)?;
        self.prepare(&host)?;
        let mut cmd = host.command(&config.flags(None));
        cmd.arg("check-program").arg(file);
        // Third-party hosts can keep the original check-program protocol.
        if let Some(path) = hints
            && config.checker.is_none()
        {
            cmd.arg("--client-proofs");
            if path
                .symlink_metadata()
                .is_ok_and(|m| m.is_file() && m.len() <= 64 * 1024 * 1024)
            {
                cmd.arg(path);
            } else {
                // A missing input requests candidates for the current source.
                cmd.arg(session.scratch.join("empty-client-proofs.json"));
            }
        }
        output(&mut cmd)
    }

    pub fn program_profile(&mut self, session: &Session, report: &Value) -> Check<Profile> {
        let (_, host, config) = Logic::package(session, report)?;
        self.profile(&host, &config.flags(None))
    }

    fn profile(&mut self, host: &Host, flags: &[String]) -> Check<Profile> {
        self.prepare(host)?;
        let key = (host.clone(), flags.to_vec());
        if let Some(p) = self.catalogs.get(&key) {
            return Ok(p.clone());
        }
        let data = output(host.command(flags).arg("catalog"))?;
        let profile: Profile =
            serde_json::from_str(&data).map_err(|e| format!("invalid catalog: {e}"))?;
        self.catalogs.insert(key, profile.clone());
        Ok(profile)
    }

    /// Resolve selected modules before reading any on-disk interfaces. A
    /// freshly edited provider always precedes its client, even during
    /// check, regardless of Cargo's root order. Never fall back to an old
    /// artifact when the selected provider fails.
    pub fn check_all<'a>(
        &mut self,
        session: &Session,
        selected: Vec<(&'a Value, Source)>,
        mut needed: BTreeSet<PathBuf>,
        mut record_error: impl FnMut(&'a Value, String) -> Check<()>,
        focus: Option<&str>,
    ) -> Check<ProofLocations<'a>> {
        let mut locations = ProofLocations::new();
        let mut pending = Vec::new();
        let mut dependencies = Vec::new();
        let resolve = |report, src: &Source, dependency| {
            Settings::resolve(session, report, src, dependency)
                .inspect_err(|e| session.diagnostic(report, e))
        };
        for (report, src) in selected {
            if report["dependency"] == true || focus.is_some_and(|id| src.path() != id) {
                let (krate, path) = src.path().split_once("::").ok_or("missing module owner")?;
                let dest = destination(&session.artifacts(), krate, path)?;
                dependencies.push((report, src, dest));
            } else {
                let settings = resolve(report, &src, false)?;
                needed.extend(settings.dependencies().cloned());
                pending.push((report, src, settings));
            }
        }
        // Resolve module-specific settings only for reachable imports.
        while let Some(i) = dependencies
            .iter()
            .position(|(_, _, dest)| needed.contains(dest))
        {
            let (report, src, _) = dependencies.remove(i);
            let settings = resolve(report, &src, true)?;
            needed.extend(settings.dependencies().cloned());
            pending.push((report, src, settings));
        }
        let mut local = BTreeSet::new();
        for (_, _, settings) in &pending {
            if (self.build || needed.contains(&settings.dest))
                && !local.insert(settings.dest.clone())
            {
                return Err(format!(
                    "ambiguous proof interface {}. Select one Cargo configuration",
                    settings.dest.display()
                ));
            }
        }
        while !pending.is_empty() {
            let Some(index) = pending
                .iter()
                .position(|(_, _, s)| s.dependencies().all(|p| !local.contains(p)))
            else {
                let names = pending
                    .iter()
                    .map(|(_, src, _)| src.path())
                    .collect::<Vec<_>>();
                let error = format!("cyclic proof imports among {}", names.join(", "));
                session.diagnostic(pending[0].0, &error);
                return Err(error);
            };
            let (report, src, settings) = pending.remove(index);
            let dest = settings.dest.clone();
            let export = local.remove(&dest);
            match self.check(session, report, &src, &settings, export) {
                Ok(book) if needed.contains(&dest) => {
                    locations.insert(
                        dest,
                        ProofLocation {
                            report,
                            src,
                            book,
                            imports: settings.imports,
                        },
                    );
                }
                Ok(_) => (),
                Err(error) => {
                    let (report, error) =
                        ProofLocation::dependency(&locations, &settings.imports, &error)
                            .unwrap_or((report, error));
                    record_error(report, error)?;
                    self.outputs.block(dest);
                }
            }
        }
        Ok(locations)
    }

    fn check(
        &mut self,
        session: &Session,
        report: &Value,
        src: &Source,
        settings: &Settings,
        export: bool,
    ) -> Check<Book> {
        let mut profile = self.profile(&settings.host, &settings.flags)?;
        let (mut archive, imports) = Archive::open(&settings.imports, &self.outputs, &mut profile)?;
        let definitions = src.definitions(report, &profile)?;
        let (book, required) = src.lower(&profile, &imports, &definitions)?;
        let api = export
            .then(|| Interface::from_book(&profile, &book, definitions.clone(), &[]))
            .transpose()?;
        archive.append(
            settings.imports.keys().cloned().collect(),
            settings.without.clone(),
            api,
            definitions,
            required,
            &book,
        )?;
        if settings.dependency && self.no_search {
            archive.recover_answers(&settings.dest);
        }
        let file = session.scratch.join("archive.json");
        let run = |action: &str| {
            output(
                settings
                    .host
                    .command(&settings.flags)
                    .arg(action)
                    .arg(&file),
            )
        };
        let mut replay = || -> Check<()> {
            if !self.no_search {
                write(&file, &archive)?;
                let jobs = run("plan-archive")?;
                archive.submit(solve(session, report, settings.solver.as_ref(), &jobs)?);
            }
            // An implicit dependency is only an input proposal. The
            // selected client's check-archive or check-program verifies
            // all of its ancestors, including their private definitions.
            // Never report or publish an implicit unit on its own.
            if settings.dependency {
                return Ok(());
            }
            write(&file, &archive)?;
            let result: Value = serde_json::from_str(&run("check-archive")?)
                .map_err(|e| format!("invalid Lean response: {e}"))?;
            if result["ok"] != true
                || result["module"] != book.module
                || result["theorems"].as_array().is_none_or(|proofs| {
                    proofs.len() != book.programs.len()
                        || proofs
                            .iter()
                            .zip(&book.programs)
                            .any(|(r, p)| r["theorem"] != p.1.id)
                })
            {
                return Err("Lean response does not cover this module".into());
            }
            Ok(())
        };
        replay().map_err(|e| {
            if imported(&e).is_some() {
                e
            } else {
                src.proof_diagnostic(&book, &e)
            }
        })?;
        if export {
            self.outputs.stage(
                session,
                settings.dest.clone(),
                &archive,
                if settings.dependency {
                    Publication::Private
                } else {
                    Publication::Artifact
                },
            )?;
        }
        if settings.dependency {
            return Ok(book);
        }
        if session.json {
            let theorems = book.programs.iter().map(|p| &p.1.id).collect::<Vec<_>>();
            println!(
                "{}",
                serde_json::json!({
                    "reason":"alaya-proof", "package_id":report["package_id"],
                    "target":report["target"], "module":src.path(), "theorems":theorems
                })
            );
        }
        let n = book.programs.len();
        let unit = if n == 1 { "proof" } else { "proofs" };
        session.status(format_args!(
            "Verified {} in {} ({n} {unit})",
            src.path(),
            src.file
        ));
        Ok(book)
    }
}
