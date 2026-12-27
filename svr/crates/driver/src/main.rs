//! Compiler checks run before source lowering. MIR is retained for inspection.
//! The source printer in Lean validates the lowered module independently.
mod owned;
mod substitution;

use std::{env, error::Error, fs, path::Path, process::Command};

fn rustc() -> Command {
    Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
}

fn extract(src: &Path, dir: &Path, transform: Option<&Path>) -> Result<(), Box<dyn Error>> {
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
    let library = dir.join("libsvr_runtime.rlib");
    let status = rustc()
        .args([
            "--edition=2024",
            "--crate-name=svr_runtime",
            "--crate-type=lib",
            "-C",
            "overflow-checks=on",
        ])
        .arg(src.join("lib.rs"))
        .arg(format!(
            "--emit=mir={},link={}",
            mir.display(),
            library.display()
        ))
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
    if let Some(root) = transform {
        let output = dir.join("transform.mir");
        let status = rustc()
            .args([
                "--edition=2024",
                "--crate-name=svr_transform",
                "--crate-type=lib",
                "-C",
                "overflow-checks=on",
                "--extern",
            ])
            .arg(format!("svr_runtime={}", library.display()))
            .args(["--emit=mir", "-o"])
            .arg(&output)
            .arg(root)
            .status()?;
        if !status.success() {
            return Err("rustc rejected the transformation".into());
        }
        let mir = fs::read_to_string(output)?;
        if !mir
            .lines()
            .any(|line| line == "fn substitute(_1: Expr, _2: usize, _3: &Expr) -> Expr {")
        {
            return Err("no typed substitute entry".into());
        }
        let calls = mir
            .lines()
            .filter(|line| line.contains(" = substitute("))
            .collect::<Vec<_>>();
        if calls.len() != 4
            || calls
                .iter()
                .any(|call| !call.contains(", copy _2, copy _3)"))
            || !mir.contains("<Expr as Clone>::clone(copy _3)")
        {
            return Err("unexpected calls in substitution MIR".into());
        }
        let code = substitution::lower(&fs::read_to_string(root)?)?;
        fs::write(
            dir.join("substitution.json"),
            serde_json::to_string_pretty(&code)? + "\n",
        )?;
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [src, output] => extract(Path::new(src), Path::new(output), None),
        [src, output, file] => extract(Path::new(src), Path::new(output), Some(Path::new(file))),
        _ => Err("svr-driver RUNTIME_SRC OUT [TRANSFORM_LIB]".into()),
    }
}
