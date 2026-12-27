//! Check a selected Cargo provider or client against the program
//! installed by Lean. A client gets only the public mathematical interface.
use crate::{
    Check,
    session::{Session, output, read},
    verify::{lake, sources},
};
use alaya::language::{Interface, Profile, Requests};
use serde_json::Value;
use std::path::Path;

fn source(session: &Session, report: &Value, item: &str) -> Check<crate::verify::Source> {
    let Ok([src]) = <[_; 1]>::try_from(sources(session, report)?) else {
        return Err(format!("expected exactly one proof module for {item}"));
    };
    if src.item != item {
        return Err(format!("expected {item}, found {}", src.item));
    }
    Ok(src)
}

fn reviewed(dir: &Path, file: &str, actual: &impl serde::Serialize) -> Check<()> {
    let input = dir.join(file);
    if read(&input)? != serde_json::to_value(actual).map_err(|e| e.to_string())? {
        return Err(format!(
            "compiled source differs from {}. Run `cargo alaya verify links` to check the public interface and client proofs.",
            input.display()
        ));
    }
    Ok(())
}

pub(crate) fn links(session: &Session, report: &Value, no_search: bool) -> Check<()> {
    let root = session.root.join("svr");
    let dir = root.join("proofs/limits");
    output(lake(&root).args(["build", "svr-link"]))?;
    let verifier = |action: &str| {
        let mut cmd = lake(&root);
        cmd.arg("env")
            .arg(root.join(".lake/build/bin/svr-link"))
            .arg(action);
        cmd
    };
    let basis: Profile =
        serde_json::from_str(&output(&mut verifier("catalog"))?).map_err(|e| e.to_string())?;
    let explicit = |role: &str, file: &str| -> Check<()> {
        if no_search {
            let jobs = Requests::decode(&output(
                verifier(role)
                    .arg(dir.join("public/api.json"))
                    .arg(dir.join(file)),
            )?)?;
            jobs.close()?;
        }
        Ok(())
    };
    let role = report["adapter"].as_str().ok_or("missing limits adapter")?;
    if role == "provider" {
        let src = source(session, report, "limits::verification::limits::BOOK")?;
        let definitions = src.definitions(report)?;
        let book = src.lower(&basis, &[], &definitions)?;
        let api = Interface::from_book(&basis, &book, definitions, &["limits::enclose"])?;
        reviewed(&dir, "public/api.json", &api)?;
        reviewed(&dir, "public/program.json", &book)?;
        explicit("library", "public/program.json").map_err(|e| src.proof_diagnostic(&book, &e))?;
        output(lake(&root).args(["build", "LimitExports", "LimitProvider"]))?;
        session.status("Verified the limits interface and provider");
    } else {
        // Only the installed public API is in scope. Checking a client does
        // not reselect the provider, a sibling binary, or other features.
        let (item, file) = match role {
            "client" => ("limit_client::consumer_laws::BOOK", "client/program.json"),
            "direct" => (
                "limits_client::direct::consumer_laws::BOOK",
                "direct/program.json",
            ),
            _ => return Err(format!("unexpected limits adapter {role}")),
        };
        let mut client = basis;
        let api: Interface = serde_json::from_value(read(&dir.join("public/api.json"))?)
            .map_err(|e| e.to_string())?;
        let imports = api.import(&mut client)?;
        let src = source(session, report, item)?;
        let book = src.lower(&client, &imports, &[])?;
        reviewed(&dir, file, &book)?;
        explicit("client", file).map_err(|e| src.proof_diagnostic(&book, &e))?;
        output(lake(&root).args(["build", "LimitLink"]))?;
        session.status(format_args!(
            "Verified {item} against the public limits contract"
        ));
    }
    Ok(())
}
