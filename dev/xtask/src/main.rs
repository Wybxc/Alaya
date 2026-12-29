//! Development entry point. No compiler internals or verifier dependency.
#![forbid(unsafe_code)]

use std::{
    env,
    path::Path,
    process::{Command, ExitCode},
};

const HELP: &str = "Usage: cargo xtask <command>

  test [group]            Run the default CI groups or one named group
  test-examples           Discover and verify all Cargo examples and guide snippets
  regression              Run positive and negative verifier controls
  extract                 Compare the test models with current rustc observations
  bench [trials] [size]   Run registration and proof replay measurements

Default groups: examples, proofs, core, links, compiler, isolation, regression
Optional groups: comparison, extended";

fn invoke(program: &str, args: &[&str]) -> Result<(), String> {
    let status = Command::new(program)
        .args(args)
        .status()
        .map_err(|e| format!("{program}: {e}"))?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("{program} {} failed ({status})", args.join(" ")))
    }
}

fn group(name: &str) -> Result<(), String> {
    invoke("bash", &["dev/ci/verify.sh", name])
}

fn run(args: &[&str]) -> Result<(), String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    env::set_current_dir(root).map_err(|e| e.to_string())?;
    match args {
        [] | ["--help" | "-h" | "help"] => println!("{HELP}"),
        ["test"] => group("all")?,
        ["test", name] => group(name)?,
        ["test-examples"] => group("examples")?,
        ["regression"] => group("regression")?,
        ["extract"] => group("extract")?,
        ["bench", params @ ..]
            if params.len() <= 2 && params.iter().all(|p| p.parse::<usize>().is_ok()) =>
        {
            invoke("lake", &["-d", "benchmarks", "exe", "registrationBench"])?;
            let mut proof = vec!["-d", "benchmarks", "exe", "proofBench"];
            proof.extend_from_slice(params);
            invoke("lake", &proof)?;
        }
        _ => return Err(HELP.into()),
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().skip(1).collect();
    match run(&args.iter().map(String::as_str).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            eprintln!("xtask: {reason}");
            ExitCode::FAILURE
        }
    }
}
