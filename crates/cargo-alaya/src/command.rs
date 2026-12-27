//! Run the compiler on a selected Cargo target. Language input is obtained
//! from the compiled HIR, never by enumerating .rs files.
use crate::{Check, programs, verify};
use serde_json::Value;
use std::{
    env, fs, io,
    path::{Path, PathBuf},
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

const HELP: &str =
    "cargo alaya [check] [--no-search] [--module PATH] [-p PACKAGE] [CARGO TARGET OPTIONS]
cargo alaya inspect [-p PACKAGE] [--lib | --example NAME | --bin NAME | --test NAME]
cargo alaya extract
cargo alaya verify [proofs | core | links | compiler | comparison | extended]

In this checkout use -p proofs, -p laws, -p contracts, -p limits or
-p limit-client for one set of examples. With no arguments check them all.
Specify a Cargo target or --module for direct checking. A module name must
select a unique active Rust path. Use inspect to see the compiler
report, extract for the program inputs, and verify for the acceptance suite.";

pub(crate) fn output(command: &mut Command) -> Check<String> {
    let out = command.output().map_err(|e| format!("{command:?}: {e}"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let panic = command.get_program() == "lake"
        && (stdout.contains("PANIC at ") || stderr.contains("PANIC at "));
    if !out.status.success() || panic {
        if !panic
            && stderr.is_empty()
            && let Ok(value) = serde_json::from_str::<Value>(&stdout)
            && let Some(diagnostic) = value["diagnostic"].as_str()
        {
            return Err(diagnostic.to_owned());
        }
        if command.get_program() == "lake" && !panic {
            // Preserve the first Lean diagnostic and its continuation. Downstream
            // missing constants often just mean a book was never installed.
            let mut lines = stdout
                .lines()
                .chain(stderr.lines())
                .skip_while(|s| !s.starts_with("error: "));
            if let Some(first) = lines.next() {
                let detail = lines
                    .take_while(|s| !s.starts_with("error: ") && !s.starts_with("info: "))
                    .take(16)
                    .collect::<Vec<_>>()
                    .join("\n");
                return Err(format!("{first}\n{detail}").trim_end().to_owned());
            }
        }
        return Err(format!("{command:?} failed\n{}{}", stdout, stderr));
    }
    String::from_utf8(out.stdout).map_err(|e| e.to_string())
}

// The compiler embedded in the wrapper and the compiler building its
// dependencies must agree on the rustc metadata format. An installed
// subcommand may have been launched by a different Cargo.
fn nightly(tool: impl AsRef<std::ffi::OsStr>) -> Command {
    let root = Path::new(env!("ALAYA_SYSROOT"));
    let mut cmd = Command::new(tool);
    cmd.env("RUSTUP_TOOLCHAIN", root)
        .env("RUSTC", root.join("bin/rustc"))
        .env("RUSTDOC", root.join("bin/rustdoc"));
    cmd
}

pub(crate) fn cargo() -> Command {
    nightly(Path::new(env!("ALAYA_SYSROOT")).join("bin/cargo"))
}

pub(crate) fn read(path: &Path) -> Check<Value> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}

pub(crate) fn write(path: &Path, value: &impl serde::Serialize) -> Check<()> {
    let mut json = serde_json::to_vec_pretty(value).map_err(|e| e.to_string())?;
    json.push(b'\n');
    fs::write(path, json).map_err(|e| format!("{}: {e}", path.display()))
}

pub(crate) struct Session {
    pub root: PathBuf,
    pub scratch: PathBuf,
}

impl Drop for Session {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.scratch);
    }
}

impl Session {
    fn new(args: &[String]) -> Check<Self> {
        let mut metadata = cargo();
        metadata.args(["metadata", "--format-version=1", "--no-deps"]);
        for (i, option) in args.iter().enumerate() {
            if option == "--manifest-path" {
                metadata
                    .arg(option)
                    .arg(args.get(i + 1).ok_or("missing Cargo manifest")?);
            } else if option.starts_with("--manifest-path=") {
                metadata.arg(option);
            }
        }
        let meta: Value =
            serde_json::from_str(&output(&mut metadata)?).map_err(|e| e.to_string())?;
        let root = PathBuf::from(
            meta["workspace_root"]
                .as_str()
                .ok_or("missing workspace root")?,
        );
        let target = PathBuf::from(
            meta["target_directory"]
                .as_str()
                .ok_or("missing target directory")?,
        );
        let out = target.join("alaya");
        fs::create_dir_all(&out).map_err(|e| e.to_string())?;
        let now = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?;
        let scratch = out.join(format!("run-{}-{}", std::process::id(), now.as_nanos()));
        fs::create_dir(&scratch).map_err(|e| e.to_string())?;
        Ok(Self { root, scratch })
    }

    pub fn joint(&self) -> bool {
        self.root.join("Alaya.lean").is_file() && self.root.join("svr/Svr.lean").is_file()
    }

    fn has_examples(&self) -> bool {
        self.root.join("crates/cargo-alaya/Cargo.toml").is_file()
            && self.root.join("svr/fixtures").is_dir()
    }

    pub fn inspect(&self, args: &[impl AsRef<str>]) -> Check<Value> {
        let mut rust = cargo();
        rust.args(["rustc", "--quiet"]);
        // Type checking and local MIR queries need no object files or
        // executable. Respect a profile explicitly selected by the user.
        if !args.iter().any(|s| {
            let s = s.as_ref();
            matches!(s, "--release" | "-r" | "--profile") || s.starts_with("--profile=")
        }) {
            rust.args(["--profile", "check"]);
        }
        rust.env_remove("ALAYA_EXAMPLES");
        if self.has_examples() {
            rust.env("ALAYA_EXAMPLES", self.root.join("examples"));
        }
        if self.root.join("Cargo.lock").exists() {
            rust.arg("--locked");
        }
        rust.args(args.iter().map(|s| s.as_ref()));
        // Each run has a new extra output. Cargo must invoke rustc even
        // when its dependencies are fresh. Never reuse a stale report.
        let report = self.scratch.join("analysis.json");
        if let Err(e) = fs::remove_file(&report)
            && e.kind() != io::ErrorKind::NotFound
        {
            return Err(e.to_string());
        }
        let status = rust
            .args(["--", "-Zmir-opt-level=0", "-Coverflow-checks=yes"])
            .arg(format!(
                "--emit=metadata={}",
                report.with_extension("rmeta").display()
            ))
            .env(
                "RUSTC_WORKSPACE_WRAPPER",
                env::current_exe().map_err(|e| e.to_string())?,
            )
            .env("ALAYA_RUSTC_REPORT", &report)
            .status()
            .map_err(|e| e.to_string())?;
        if !status.success() {
            return Err("Rust compilation or compiler binding failed".into());
        }
        read(&report)
    }
}

fn module_arg(args: &mut Vec<String>) -> Check<Option<String>> {
    let mut module = None;
    let mut cargo_args = Vec::new();
    let mut it = std::mem::take(args).into_iter();
    while let Some(arg) = it.next() {
        let name = if arg == "--module" {
            it.next().ok_or("--module needs a Rust path")?
        } else if let Some(path) = arg.strip_prefix("--module=") {
            path.to_owned()
        } else {
            cargo_args.push(arg);
            continue;
        };
        if name.starts_with('-') || name.split("::").any(str::is_empty) {
            return Err("--module needs a Rust path".into());
        }
        if module.replace(name).is_some() {
            return Err("select one --module per check".into());
        }
    }
    *args = cargo_args;
    Ok(module)
}

pub fn run(mut args: Vec<String>) -> Check<()> {
    if args.iter().any(|a| matches!(a.as_str(), "-h" | "--help")) {
        println!("{HELP}");
        return Ok(());
    }
    if matches!(args.first().map(String::as_str), Some("-V" | "--version")) {
        println!("cargo-alaya {}", env!("CARGO_PKG_VERSION"));
        return Ok(());
    }
    let verb = if args.first().is_some_and(|s| !s.starts_with('-')) {
        args.remove(0)
    } else {
        "check".into()
    };
    let no_search = args.iter().any(|s| s == "--no-search");
    args.retain(|s| s != "--no-search");
    let module = module_arg(&mut args)?;
    if module.is_some() && verb != "check" {
        return Err("--module selects a proof module for check".into());
    }
    let session = Session::new(&args)?;
    match verb.as_str() {
        "inspect" if !no_search => {
            let report = session.inspect(&args)?;
            println!(
                "{}",
                serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
            );
        }
        "extract" if args.is_empty() && !no_search && session.joint() => {
            programs::extract(&session)?
        }
        "verify" if args.len() <= 1 && !no_search && session.joint() => {
            let status = nightly("bash")
                .current_dir(&session.root)
                .arg("scripts/verify.sh")
                .args(&args)
                .status()
                .map_err(|e| e.to_string())?;
            if !status.success() {
                return Err("acceptance suite failed".into());
            }
        }
        "check" => {
            if module.is_none() && session.joint() && workspace(&session, &args, no_search)? {
                return Ok(());
            }
            if session.has_examples()
                && args.iter().any(|s| s == "contracts")
                && !args
                    .iter()
                    .any(|s| matches!(s.as_str(), "--lib" | "--bin" | "--test" | "--example"))
            {
                args.push("--lib".into());
            }
            let report = session.inspect(&args)?;
            let bound = programs::check_target(&session, &report)?;
            if !bound
                && report["declarations"]
                    .as_array()
                    .is_some_and(|a| !a.is_empty())
            {
                eprintln!(
                    "cargo alaya: found Rust model or trait declarations. Only proof modules have a Lean interpretation for this target."
                );
            }
            if module.is_some()
                || !bound
                || report["books"].as_array().is_some_and(|b| !b.is_empty())
            {
                verify::books(&session, &report, module.as_deref(), no_search)?;
            }
        }
        _ => return Err(HELP.into()),
    }
    Ok(())
}

/// Package shortcuts select complete checked examples. Supplying explicit
/// Cargo target flags always goes through the direct target path.
fn workspace(session: &Session, args: &[String], no_search: bool) -> Check<bool> {
    match args {
        [] => {
            verify::pure_examples(session)?;
            verify::program_examples(session, no_search)?;
            programs::contracts(session)?;
            programs::links(session, true, no_search)?;
        }
        [flag, name] if matches!(flag.as_str(), "-p" | "--package") => match name.as_str() {
            "proofs" => verify::pure_examples(session)?,
            "laws" => verify::program_examples(session, no_search)?,
            "contracts" => programs::contracts(session)?,
            "limits" => programs::links(session, false, no_search)?,
            "limit-client" => programs::links(session, true, no_search)?,
            _ => return Ok(false),
        },
        _ => return Ok(false),
    }
    Ok(true)
}
