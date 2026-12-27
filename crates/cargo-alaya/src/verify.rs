//! Elaborate the modules selected by rustc. For the workspace examples,
//! Lake checks independently stated theorems and tracks the actual inputs.
//! Other targets are replayed directly with a fresh Lean environment.
use crate::{
    Check,
    session::{Session, output, read, write},
};
use alaya::Definition;
use alaya::language::{Book, DefaultSolver, Law, Profile, Requests, elaborate};
use serde::Deserialize;
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Deserialize)]
pub(crate) struct Source {
    file: String,
    pub item: String,
    module: String,
    text: String,
    definitions: Vec<String>,
}

#[derive(Deserialize)]
struct Example {
    profile: String,
    #[serde(default)]
    without: Vec<String>,
    program: String,
    target: String,
    #[serde(default)]
    comparison: bool,
}

const PURE: [(&str, &str); 6] = [
    ("proofs::compare::BOOK", "values"),
    ("proofs::functions::BOOK", "functions"),
    ("proofs::steps::BOOK", "steps"),
    ("proofs::nesting::BOOK", "nesting"),
    ("proofs::structural::BOOK", "structural"),
    ("proofs::induction::BOOK", "induction"),
];

pub(crate) fn lake(root: &Path) -> Command {
    let mut cmd = Command::new("lake");
    cmd.current_dir(root)
        .env_remove("LD_LIBRARY_PATH")
        .env_remove("DYLD_LIBRARY_PATH");
    cmd
}

pub(crate) fn sources(session: &Session, report: &Value) -> Check<Vec<Source>> {
    let mut sources: Vec<Source> =
        serde_json::from_value(report["books"].clone()).map_err(|e| e.to_string())?;
    if sources.is_empty() {
        return Err("no #[alaya::module] in the compiled target".into());
    }
    for src in &mut sources {
        if let Ok(file) = session.root.join(&src.file).canonicalize()
            && let Ok(short) = file.strip_prefix(&session.root)
        {
            src.file = short.display().to_string();
        }
    }
    Ok(sources)
}

fn coverage<'a>(sources: &[Source], expected: impl Iterator<Item = &'a str>) -> Check<()> {
    let expected: BTreeSet<_> = expected.collect();
    let actual: BTreeSet<_> = sources.iter().map(|s| s.item.as_str()).collect();
    if actual.len() != sources.len() || actual != expected {
        return Err(format!(
            "proof module coverage differs. Expected {expected:?}, got {actual:?}"
        ));
    }
    Ok(())
}

struct Checker {
    root: PathBuf,
    tool: &'static str,
    catalogs: BTreeMap<Vec<String>, Profile>,
    examples: BTreeMap<String, Example>,
}

impl Checker {
    fn build(session: &Session, svr: bool) -> Check<Self> {
        let (root, tool) = if svr {
            (session.root.join("svr"), "svr-proof")
        } else if session.joint() {
            (session.root.clone(), "alaya-proof")
        } else {
            let home = env::var_os("ALAYA_HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|| {
                    Path::new(env!("CARGO_MANIFEST_DIR"))
                        .ancestors()
                        .nth(2)
                        .unwrap()
                        .into()
                });
            (home, "alaya-proof")
        };
        output(lake(&root).args(["build", tool]))?;
        let examples = if svr {
            serde_json::from_str(include_str!("programs/books.json")).map_err(|e| e.to_string())?
        } else {
            BTreeMap::new()
        };
        Ok(Self {
            root,
            tool,
            catalogs: BTreeMap::new(),
            examples,
        })
    }

    fn flags(&self, session: &Session, src: &Source) -> Check<Vec<String>> {
        let mut flags = Vec::new();
        if !self.examples.is_empty() {
            let info = self
                .examples
                .get(&src.item)
                .ok_or_else(|| format!("no logical profile for {}", src.item))?;
            flags.extend(["--profile".into(), info.profile.clone()]);
            for name in &info.without {
                flags.extend(["--without".into(), name.clone()]);
            }
        } else if session.joint() && src.item == PURE[0].0 {
            flags.extend(["--without".into(), "Eq.trans".into()]);
        }
        Ok(flags)
    }

    fn command(&self, flags: &[String]) -> Command {
        let mut cmd = lake(&self.root);
        cmd.arg("env")
            .arg(self.root.join(".lake/build/bin").join(self.tool))
            .args(flags);
        cmd
    }

    fn lower(&mut self, src: &Source, flags: &[String], definitions: &[Definition]) -> Check<Book> {
        if !self.catalogs.contains_key(flags) {
            let data = output(self.command(flags).arg("catalog"))?;
            self.catalogs.insert(
                flags.to_vec(),
                serde_json::from_str(&data).map_err(|e| e.to_string())?,
            );
        }
        src.lower(&self.catalogs[flags], &[], definitions)
    }
}

impl Source {
    fn path(&self) -> &str {
        self.item.strip_suffix("::BOOK").unwrap_or(&self.item)
    }

    pub fn definitions(&self, report: &Value) -> Check<Vec<Definition>> {
        crate::definitions::resolve(report, &self.definitions)
            .map_err(|e| format!("{} ({}): {e}", self.file, self.item))
    }

    pub fn lower(
        &self,
        profile: &Profile,
        imports: &[Law],
        definitions: &[Definition],
    ) -> Check<Book> {
        if self.definitions.len() != definitions.len() {
            return Err(format!(
                "{}: definition imports differ from the installed context",
                self.file
            ));
        }
        let profile = profile.with_definitions(definitions)?;
        let book =
            elaborate(&self.text, &profile, imports).map_err(|e| format!("{}:{e}", self.file))?;
        if book.module != self.module {
            return Err(format!("source module does not match {}", self.item));
        }
        Ok(book)
    }
}

pub fn select<'a>(
    session: &Session,
    targets: &[&'a Value],
    path: &str,
) -> Check<(&'a Value, Source)> {
    let mut candidates = Vec::new();
    for &report in targets {
        if report["books"].as_array().is_some_and(|b| !b.is_empty()) {
            candidates.extend(
                sources(session, report)?
                    .into_iter()
                    .map(|src| (report, src)),
            );
        }
    }
    let suffix = format!("::{path}");
    let exact = candidates.iter().any(|(_, s)| s.path() == path);
    let mut matches = candidates
        .iter()
        .enumerate()
        .filter_map(|(i, (_, s))| {
            let selected = if exact {
                s.path() == path
            } else if let Some(local) = path.strip_prefix("crate::") {
                s.path().split_once("::").is_some_and(|(_, p)| p == local)
            } else {
                s.path().ends_with(&suffix)
            };
            selected.then_some(i)
        })
        .collect::<Vec<_>>();
    let reason = match matches.as_slice() {
        [i] => return Ok(candidates.swap_remove(*i)),
        [] if candidates.is_empty() => {
            return Err(format!(
                "no active proof module {path} in the selected Cargo targets"
            ));
        }
        [] => {
            matches.extend(0..candidates.len());
            "no active proof module"
        }
        _ => "ambiguous proof module",
    };
    let mut names = matches
        .into_iter()
        .map(|i| {
            let (report, src) = &candidates[i];
            let target = &report["target"];
            format!(
                "{} ({} {}{})",
                src.path(),
                target["kind"][0].as_str().unwrap_or("target"),
                target["name"].as_str().unwrap_or_default(),
                if report["test"] == true { ", test" } else { "" }
            )
        })
        .collect::<Vec<_>>();
    names.sort_unstable();
    Err(format!(
        "{reason} {path}. Choose one of {}",
        names.join(", ")
    ))
}

pub fn books(session: &Session, report: &Value, selected: &[Source], no_search: bool) -> Check<()> {
    let mut checker = Checker::build(session, session.joint() && report["adapter"] == "laws")?;
    let ir = session.scratch.join("book.json");
    let answers = session.scratch.join("answers.json");
    for src in selected {
        let flags = checker.flags(session, src)?;
        let definitions = src.definitions(report)?;
        let book = checker.lower(src, &flags, &definitions)?;
        write(&ir, &book)?;
        let file = session.scratch.join("definitions.json");
        if !definitions.is_empty() {
            write(&file, &definitions)?;
        }
        let verifier = || {
            let mut cmd = checker.command(&flags);
            if !definitions.is_empty() {
                cmd.arg("--definitions").arg(&file);
            }
            cmd
        };
        let replay = || -> Check<()> {
            if no_search {
                output(verifier().args(["check", "--no-search"]).arg(&ir))?;
            } else {
                let requests = Requests::decode(&output(verifier().arg("plan").arg(&ir))?)?;
                let results = requests.solve(&DefaultSolver)?;
                write(&answers, &results)?;
                output(verifier().arg("check").arg(&ir).arg(&answers))?;
            }
            Ok(())
        };
        replay().map_err(|e| format!("{} ({})\n{e}", src.file, src.item))?;
        let n = book.programs.len();
        let unit = if n == 1 { "proof" } else { "proofs" };
        session.status(format_args!(
            "Verified {} in {} ({n} {unit})",
            src.path(),
            src.file
        ));
    }
    Ok(())
}

pub fn pure_examples(session: &Session, report: &Value) -> Check<()> {
    let sources = sources(session, report)?;
    coverage(&sources, PURE.iter().map(|(item, _)| *item))?;
    let mut checker = Checker::build(session, false)?;
    let dir = session.root.join("target/alaya/books");
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    // Keep two simultaneous checks from mixing different sets of inputs
    // between staging and Lake's final read.
    let lock = fs::File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(dir.join(".lock"))
        .map_err(|e| e.to_string())?;
    lock.lock().map_err(|e| e.to_string())?;
    let mut total = 0;
    for src in sources {
        let flags = checker.flags(session, &src)?;
        let book = checker.lower(&src, &flags, &[])?;
        let (_, key) = PURE.iter().find(|(item, _)| *item == src.item).unwrap();
        let file = dir.join(format!("{key}.json"));
        let bytes = serde_json::to_vec(&book).map_err(|e| e.to_string())?;
        if fs::read(&file).as_deref().ok() != Some(&bytes) {
            let temp = file.with_extension("tmp");
            fs::write(&temp, &bytes)
                .and_then(|()| fs::rename(&temp, &file))
                .map_err(|e| format!("{}: {e}", file.display()))?;
        }
        total += book.programs.len();
    }
    output(lake(&session.root).args([
        "build",
        "FunctionBook",
        "Steps",
        "NestingBook",
        "StructuralBook",
        "InductionBook",
    ]))?;
    session.status(format_args!("Verified {total} Alaya proofs without search"));
    Ok(())
}

pub fn program_examples(session: &Session, report: &Value, no_search: bool) -> Check<()> {
    let sources = sources(session, report)?;
    let comparison = report["features"]
        .as_array()
        .is_some_and(|features| features.iter().any(|f| f == "comparison"));
    let mut checker = Checker::build(session, true)?;
    coverage(
        &sources,
        checker
            .examples
            .iter()
            .filter(|(_, b)| comparison || !b.comparison)
            .map(|(k, _)| k.as_str()),
    )?;
    let mut total = 0;
    let mut build = lake(&checker.root);
    build.arg("build");
    for src in sources {
        let flags = checker.flags(session, &src)?;
        let book = checker.lower(&src, &flags, &[])?;
        let info = &checker.examples[&src.item];
        let input = checker.root.join(&info.program);
        if read(&input)? != serde_json::to_value(&book).map_err(|e| e.to_string())? {
            return Err(format!(
                "{} differs from {}. Run `cargo alaya -p laws --module {}` to check edited sources directly. See docs/programs/acceptance.md to regenerate review inputs.",
                src.file,
                input.display(),
                src.path()
            ));
        }
        // Keep the same installed targets and permissions in both modes.
        // A stored solver answer cannot fill a hole in an explicit check.
        if no_search {
            let plan = output(checker.command(&flags).arg("plan").arg(&input))?;
            Requests::decode(&plan)?
                .close()
                .map_err(|e| format!("{}:{e}", src.file))?;
        }
        total += book.programs.len();
        build.arg(&info.target);
    }
    output(&mut build)?;
    session.status(format_args!(
        "Verified {total} SVR proofs against their installed Lean statements"
    ));
    Ok(())
}
