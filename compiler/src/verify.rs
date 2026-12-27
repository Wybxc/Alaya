//! Elaborate the exact modules selected by rustc, then replay them in a
//! separate Lean process. No fact comes from the compiler adapter.
use crate::{
    Check,
    command::{Session, output, write},
};
use alaya::language::{DefaultSolver, Profile, Requests, elaborate};
use serde::Deserialize;
use serde_json::Value;
use std::{
    collections::BTreeMap,
    env,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(Deserialize)]
struct Source {
    file: String,
    item: String,
    module: String,
    text: String,
}

pub(crate) fn lake(root: &Path) -> Command {
    let mut cmd = Command::new("lake");
    cmd.current_dir(root)
        .env_remove("LD_LIBRARY_PATH")
        .env_remove("DYLD_LIBRARY_PATH");
    cmd
}

fn profile(item: &str) -> Check<&'static str> {
    Ok(match item {
        "svr_examples::addition::BOOK" => "zero",
        "svr_examples::simplification::BOOK" => "simplify",
        "svr_examples::substitution::BOOK" => "substitution",
        "svr_examples::trees::BOOK" => "trees",
        "svr_examples::transport::lambda::BOOK" | "svr_examples::casts::lambda::BOOK" => "stlc",
        _ => return Err(format!("no SVR logical profile for {item}")),
    })
}

pub fn books(session: &Session, report: &Value, no_search: bool) -> Check<()> {
    let sources: Vec<Source> =
        serde_json::from_value(report["books"].clone()).map_err(|e| e.to_string())?;
    if sources.is_empty() {
        return Err("no #[alaya::module] in the compiled target".into());
    }
    let svr = session.joint() && report["crate"] == "svr_examples";
    let (root, tool) = if svr {
        (session.root.join("svr"), "svr-proof")
    } else {
        let home = if session.joint() {
            session.root.clone()
        } else {
            env::var_os("ALAYA_HOME")
                .map(PathBuf::from)
                .unwrap_or_else(|| {
                    Path::new(env!("CARGO_MANIFEST_DIR"))
                        .parent()
                        .unwrap()
                        .into()
                })
        };
        (home, "alaya-proof")
    };
    output(lake(&root).args(["build", tool]))?;
    let mut catalogs: BTreeMap<&str, Profile> = BTreeMap::new();
    let ir = session.scratch.join("book.json");
    let answers = session.scratch.join("answers.json");
    for src in sources {
        // This exercise derives transitivity itself. Use the same restricted
        // catalog as the independently stated function book.
        let name = if svr {
            profile(&src.item)?
        } else if session.joint() && src.item == "proofs::compare::BOOK" {
            "without-transitivity"
        } else {
            ""
        };
        let verifier = || {
            let mut cmd = lake(&root);
            cmd.arg("env").arg(root.join(".lake/build/bin").join(tool));
            if svr {
                cmd.args(["--profile", name]);
            } else if !name.is_empty() {
                cmd.args(["--without", "Eq.trans"]);
            }
            cmd
        };
        if !catalogs.contains_key(name) {
            let data = output(verifier().arg("catalog"))?;
            catalogs.insert(
                name,
                serde_json::from_str(&data).map_err(|e| e.to_string())?,
            );
        }
        let book =
            elaborate(&src.text, &catalogs[name], &[]).map_err(|e| format!("{}:{e}", src.file))?;
        if book.module != src.module {
            return Err(format!("source module does not match {}", src.item));
        }
        write(&ir, &book)?;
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
        println!(
            "Verified {} ({} proof functions)",
            src.file,
            book.programs.len()
        );
    }
    Ok(())
}
