//! Cargo subcommand surface. Cargo owns package, target and feature selection.
use crate::{
    Check,
    library::Libraries,
    link::Registry,
    session::{Session, cargo, nightly, output},
    targets::Mode,
    validation,
    verification::Program,
    verify,
};
use serde_json::Value;
use std::{collections::HashSet, path::Path};

const PROOF_OPTIONS: &str = "Proof options:
      --module <PATH>    Replay one active proof module by Rust path
      --no-search        Disable solver calls for proof holes
      --deny-unverified  Reject unsupported bodies, uninterpreted declarations and empty checks";

fn help(verb: Option<&str>) -> Check<()> {
    match verb {
        None | Some("help") => println!(
            "Verify Rust functions and proof modules with Cargo and Lean

Usage: cargo alaya [check] [OPTIONS]
       cargo alaya <COMMAND> [OPTIONS]

Commands:
  check      Check selected Cargo targets and replay their proofs (default)
  build      Check and publish replayable interfaces under target/alaya
  inspect    Print compiler reports as JSON without running Lean
  extract    Compare the Alaya workspace's program inputs across providers
  verify     Run the workspace acceptance suite or one of its groups
  help       Show help for a command

{PROOF_OPTIONS}

Cargo options:
  -p, --package <SPEC>   Select a package (can be repeated)
      --workspace        Select all workspace members
      --exclude <SPEC>   Exclude a package from the workspace selection
      --lib              Check only library targets
      --bin <NAME>       Check a named binary
      --example <NAME>   Check a named example
      --test <NAME>      Check a named integration test
      --all-targets      Check all Cargo targets
  -F, --features <LIST>  Enable features
      --keep-going       Continue checking independent functions and targets after a failure
  -m, --manifest-path <PATH>  Path to Cargo.toml
  -q, --quiet            Suppress progress
  -v, --verbose...       Show Cargo details and all unsupported functions
  -h, --help             Print help
  -V, --version          Print version

Run 'cargo alaya help check' for the full Cargo options."
        ),
        Some(command @ ("check" | "build" | "inspect")) => {
            println!("Usage: cargo alaya {command} [OPTIONS]\n");
            if command != "inspect" {
                println!("{PROOF_OPTIONS}\n");
            } else {
                println!("Print a JSON object with a targets array of compiler reports.\n");
            }
            // Keep Cargo's option help in sync with the pinned toolchain.
            let text = output(cargo().args(["check", "--help"]))?;
            for line in text.lines().skip_while(|s| *s != "Options:") {
                if !line.contains("--unit-graph") {
                    println!("{line}");
                }
            }
        }
        Some("verify") => {
            println!("Usage: cargo alaya verify [proofs|core|links|compiler|comparison|extended]")
        }
        Some("extract") => println!("Usage: cargo alaya extract [CARGO OPTIONS]"),
        Some(name) => {
            return Err(format!(
                "unknown command {name:?}. See `cargo alaya --help`"
            ));
        }
    }
    Ok(())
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
    if args.first().is_some_and(|s| s == "help") {
        return help(args.get(1).map(String::as_str));
    }
    if args.iter().any(|a| matches!(a.as_str(), "-h" | "--help")) {
        return help(
            args.first()
                .filter(|s| !s.starts_with('-'))
                .map(String::as_str),
        );
    }
    if args
        .iter()
        .any(|a| matches!(a.as_str(), "-V" | "--version" | "-vV"))
    {
        println!("cargo-alaya {}", env!("CARGO_PKG_VERSION"));
        if args
            .iter()
            .any(|a| matches!(a.as_str(), "-v" | "--verbose" | "-vV"))
        {
            print!("{}", output(cargo().arg("-vV"))?);
            print!(
                "{}",
                output(nightly(Path::new(env!("ALAYA_SYSROOT")).join("bin/rustc")).arg("-vV"))?
            );
        }
        return Ok(());
    }
    let verb = if args.first().is_some_and(|s| !s.starts_with('-')) {
        args.remove(0)
    } else {
        "check".into()
    };
    if !matches!(
        verb.as_str(),
        "check" | "build" | "inspect" | "verify" | "extract"
    ) {
        return Err(format!(
            "unknown command {verb:?}. See `cargo alaya --help`"
        ));
    }
    let no_search = args.iter().any(|s| s == "--no-search");
    let deny = args.iter().any(|s| s == "--deny-unverified");
    args.retain(|s| s != "--no-search" && s != "--deny-unverified");
    let module = module_arg(&mut args)?;
    if (module.is_some() || no_search || deny) && !matches!(verb.as_str(), "check" | "build") {
        return Err("--module, --deny-unverified and --no-search require check or build".into());
    }
    let session = Session::new(&args)?;
    match verb.as_str() {
        "inspect" => {
            let reports = session.reports(&args, Mode::Inspect)?;
            let data = serde_json::json!({"targets":reports});
            println!(
                "{}",
                serde_json::to_string_pretty(&data).map_err(|e| e.to_string())?
            );
        }
        "check" | "build" | "extract" if verb != "extract" || !args.is_empty() => {
            let mut libraries = Libraries::new(verb == "build", no_search);
            let mode = if verb == "extract" {
                Mode::Extract
            } else if let Some(path) = module.as_deref() {
                Mode::Module(path)
            } else {
                Mode::Check
            };
            let result = check(&session, &args, mode, &mut libraries, deny).and_then(|()| {
                if libraries.build {
                    libraries.outputs.publish(&session)
                } else {
                    Ok(())
                }
            });
            if session.json {
                println!(
                    "{}",
                    serde_json::json!({"reason":"build-finished","success":result.is_ok()})
                );
            }
            result?;
        }
        "verify" | "extract" if !session.joint() => {
            return Err(format!("{verb} runs in the Alaya workspace"));
        }
        "extract" if args.is_empty() => validation::extract(&session)?,
        "verify" if args.len() <= 1 => {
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
        _ => {
            return Err(format!(
                "unexpected arguments. See `cargo alaya help {verb}`"
            ));
        }
    }
    Ok(())
}

fn check(
    session: &Session,
    args: &[String],
    mode: Mode<'_>,
    libraries: &mut Libraries,
    deny: bool,
) -> Check<()> {
    let mut reports = session.reports(args, mode)?;
    // Keep the configurations apart in inspect. A test harness
    // with identical proof, definition and MIR inputs needs only
    // one replay. A cfg(test) difference must survive this step.
    reports.sort_by_key(|r| r["test"] == true);
    let mut targets: Vec<&Value> = Vec::new();
    for report in &reports {
        if report["test"] == true
            && targets.iter().any(|other| {
                other["test"] == false
                    && report["dependency"] == other["dependency"]
                    && report.as_object().unwrap().iter().all(|(k, v)| {
                        matches!(k.as_str(), "test" | "function_ids" | "math_ids")
                            || other.get(k) == Some(v)
                    })
            })
        {
            continue;
        }
        targets.push(report);
    }
    // One implicit provider can be replayed by both a Rust function and
    // a proof module. Report each error once per compiler configuration.
    let keep = !matches!(mode, Mode::Module(_)) && args.iter().any(|s| s == "--keep-going");
    let mut failures = HashSet::new();
    let mut record_error = |report, error: String| -> Check<()> {
        if keep && !failures.insert((report, error.clone())) {
            return Ok(());
        }
        session.diagnostic(report, &error);
        if !keep {
            return Err(error);
        }
        eprintln!("error: {error}");
        Ok(())
    };
    if let Mode::Module(path) = mode {
        let mut books = Vec::new();
        for &report in &targets {
            for source in verify::sources(session, report)? {
                books.push((report, source));
            }
        }
        let focus = verify::select(&books, path).inspect_err(|e| {
            let mut roots = targets.iter().filter(|r| r["dependency"] != true);
            if let (Some(&target), None) = (roots.next(), roots.next()) {
                session.diagnostic(target, e);
            }
        })?;
        libraries.check_all(
            session,
            books,
            Default::default(),
            record_error,
            Some(&focus),
        )?;
        return Ok(());
    }
    let mut checked = 0;
    let mut proofs = Vec::new();
    let mut programs = Vec::new();
    let registry = Registry::new(&targets)?;
    for report in targets {
        let mut rejected = Vec::new();
        let result = if mode == Mode::Extract {
            validation::check_target(session, report)
        } else {
            check_target(
                session,
                &registry,
                report,
                deny || libraries.build,
                &mut proofs,
                &mut programs,
                &mut rejected,
            )
        };
        for message in rejected {
            record_error(report, message)?;
        }
        match result {
            Ok(active) => checked += usize::from(active),
            Err(error) => record_error(report, error)?,
        }
    }
    // Check current providers before clients. During an ordinary check only
    // interfaces needed by a selected proof or program have to be staged.
    let needed = programs.iter().flat_map(Program::dependencies).collect();
    let locations = libraries.check_all(session, proofs, needed, &mut record_error, None)?;
    for mut program in programs {
        let mut rejected = Vec::new();
        if let Err(e) = program.check(session, libraries, &registry, keep, &mut rejected) {
            rejected.push(e);
        }
        for e in rejected {
            let (target, message) = program.diagnostic(&locations, e);
            record_error(target, message)?;
        }
    }
    let count = failures.len();
    if count != 0 {
        let noun = if count == 1 { "error" } else { "errors" };
        return Err(format!("verification failed with {count} {noun}"));
    }
    if checked == 0 {
        if mode == Mode::Extract {
            return Err("no reviewed program inputs for the selected targets".into());
        }
        let message = "No checkable Rust bodies or Alaya proofs in the selected Cargo targets";
        if deny || libraries.build {
            return Err(message.into());
        }
        session.status(message);
    }
    Ok(())
}

fn check_target<'a>(
    session: &Session,
    registry: &Registry<'a>,
    report: &'a Value,
    strict: bool,
    proofs: &mut Vec<(&'a Value, verify::Source)>,
    programs: &mut Vec<Program<'a>>,
    rejected: &mut Vec<String>,
) -> Check<bool> {
    let sources = verify::sources(session, report)?;
    let active = !sources.is_empty();
    proofs.extend(sources.into_iter().map(|src| (report, src)));
    if report["dependency"] == true {
        // Only the reachable functions and proof modules enter the client.
        return Ok(false);
    }
    if report["declarations"]
        .as_array()
        .is_some_and(|ds| ds.iter().any(|d| d["interpretation"].is_null()))
    {
        let message = format!(
            "Found model or trait declarations in {}. They require a separate Lean interpretation.",
            report["crate"].as_str().unwrap_or_default()
        );
        if strict {
            rejected.push(message);
        } else {
            session.status(message);
        }
    }
    if let Some(program) = Program::read(session, registry, report, strict, rejected)? {
        programs.push(program);
        return Ok(true);
    }
    Ok(active)
}
