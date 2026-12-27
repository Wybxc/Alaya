use std::{env, path::PathBuf, process::Command};

fn main() {
    let rustc = env::var_os("RUSTC").unwrap();
    let output = Command::new(rustc)
        .args(["--print", "sysroot"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "could not find the compiler sysroot"
    );
    let root = PathBuf::from(String::from_utf8(output.stdout).unwrap().trim());
    println!("cargo:rustc-env=ALAYA_SYSROOT={}", root.display());
    let lib = root.join("lib");
    println!("cargo:rustc-link-search=native={}", lib.display());
    if std::env::var("CARGO_CFG_TARGET_FAMILY").unwrap() == "unix" {
        println!("cargo:rustc-link-arg=-Wl,-rpath,{}", lib.display());
    }
    println!("cargo:rerun-if-env-changed=RUSTC");
    println!("cargo:rerun-if-changed=build.rs");
}
