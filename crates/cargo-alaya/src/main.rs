#![feature(rustc_private)]
#![forbid(unsafe_code)]

fn main() -> std::process::ExitCode {
    cargo_alaya::run(None)
}
