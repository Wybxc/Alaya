//! Check the actual Cargo provider and both clients against the programs
//! installed by Lean. A client gets only the public mathematical interface.
use crate::{
    Check,
    command::{Session, output, read},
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

pub(crate) fn links(session: &Session, clients: bool, no_search: bool) -> Check<()> {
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
    let provider = session.inspect(&["-p", "limits", "--lib", "--features", "proofs"])?;
    let src = source(session, &provider, "limits::verification::limits::BOOK")?;
    let definitions = src.definitions(&provider)?;
    let book = src.lower(&basis, &[], &definitions)?;
    let api = Interface::from_book(&basis, &book, definitions, &["limits::enclose"])?;
    reviewed(&dir, "public/api.json", &api)?;
    reviewed(&dir, "public/program.json", &book)?;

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
    explicit("library", "public/program.json")?;
    if clients {
        let mut client = basis;
        let imports = api.import(&mut client)?;
        for (flags, item, file) in [
            (
                &["--lib"][..],
                "limit_client::consumer_laws::BOOK",
                "client/program.json",
            ),
            (
                &["--bin", "limits-client"][..],
                "limits_client::direct::consumer_laws::BOOK",
                "direct/program.json",
            ),
        ] {
            let mut args = vec!["-p", "limit-client", "--features", "proofs"];
            args.extend(flags);
            let report = session.inspect(&args)?;
            let book = source(session, &report, item)?.lower(&client, &imports, &[])?;
            reviewed(&dir, file, &book)?;
            explicit("client", file)?;
        }
        output(lake(&root).args(["build", "LimitLink"]))?;
        println!("Verified the limits provider and both clients against the public contract");
    } else {
        output(lake(&root).args(["build", "LimitExports", "LimitProvider"]))?;
        println!("Verified the limits interface and provider");
    }
    Ok(())
}
