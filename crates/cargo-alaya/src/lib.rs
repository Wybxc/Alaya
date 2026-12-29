//! Cargo orchestration for the public verifier.
#![feature(rustc_private)]
#![forbid(unsafe_code)]

mod archive;
mod command;
mod diagnostics;
mod library;
mod link;
pub mod session;
mod targets;
pub use targets::TargetReport;
mod verification;
mod verify;

use std::{env, process::ExitCode};
pub type Check<T> = Result<T, String>;

fn dispatch() -> Check<ExitCode> {
    if let Some(status) = svr_rustc::wrapper() {
        return status;
    }
    let mut args = env::args().skip(1).collect::<Vec<_>>();
    if args.first().is_some_and(|a| a == "alaya") {
        args.remove(0);
    }
    command::run(args)?;
    Ok(ExitCode::SUCCESS)
}

pub fn run() -> ExitCode {
    match dispatch() {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(101)
        }
    }
}
