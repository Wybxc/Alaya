//! Compiler checks run before source lowering. MIR is retained for inspection.
//! The source printer in Lean validates the lowered module independently.
mod owned;

use std::{env, error::Error, fs, path::Path, process::Command};

fn rustc() -> Command {
    Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
}

fn extract(src: &Path, dir: &Path) -> Result<(), Box<dyn Error>> {
    let cfg = rustc().args(["--print", "cfg"]).output()?;
    if !cfg.status.success()
        || !String::from_utf8(cfg.stdout)?
            .lines()
            .any(|line| line == "target_pointer_width=\"64\"")
    {
        return Err("the representation proof requires a 64-bit target".into());
    }
    fs::create_dir_all(dir)?;
    let mir = dir.join("runtime.mir");
    let status = rustc()
        .args([
            "--edition=2024",
            "--crate-name=svr_runtime",
            "--crate-type=lib",
            "--emit=mir",
            "-C",
            "overflow-checks=on",
        ])
        .arg(src.join("lib.rs"))
        .arg("-o")
        .arg(&mir)
        .status()?;
    if !status.success() {
        return Err("rustc rejected the runtime".into());
    }
    let typed = fs::read_to_string(&mir)?;
    if !typed
        .lines()
        .any(|line| line == "fn simplify(_1: Expr) -> Expr {")
    {
        return Err("no matching typed entry in rustc output".into());
    }
    let code = owned::lower(&fs::read_to_string(src.join("simplifier.rs"))?)?;
    fs::write(
        dir.join("owned.json"),
        serde_json::to_string_pretty(&code)? + "\n",
    )?;
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    let [src, output] = args.as_slice() else {
        return Err("svr-driver RUNTIME_SRC OUT".into());
    };
    extract(Path::new(src), Path::new(output))
}
