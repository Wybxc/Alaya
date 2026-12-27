//! Compare compiler-selected inputs with the artifacts consumed by Lean.
use crate::{
    Check,
    command::{Session, cargo, output, read, write},
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};

type Targets = BTreeMap<String, String>;

fn shape(m: &Value) -> Check<String> {
    let name = match m {
        Value::String(tag) => match tag.as_str() {
            "expr" => "Expr",
            "int" => "Int",
            "nat" => "Nat",
            _ => return Err(format!("unknown mathematical sort {tag}")),
        },
        _ if m.get("pair").is_some() => {
            return Ok(format!(
                "({},{})",
                shape(&m["pair"]["left"])?,
                shape(&m["pair"]["right"])?
            ));
        }
        _ if m.get("loan").is_some() => {
            return Ok(format!(
                "svr_spec::math::Loan<{}>",
                shape(&m["loan"]["value"])?
            ));
        }
        _ => return Err(format!("unexpected mathematical sort {m}")),
    };
    Ok(format!("svr_spec::math::{name}"))
}

fn models(declarations: &Value, types: &Value) -> Check<()> {
    // The two signed widths share a sort. Check both sides of the projection.
    let expected = [
        ("integer", "integer", "i64"),
        ("word", "word", "i32"),
        ("index", "index", "usize"),
        ("tree", "tree", "svr_runtime::simplifier::Expr"),
        ("boxed", "boxed", "Box<svr_runtime::simplifier::Expr>"),
        ("pair", "pair", "(i32,i32)"),
        ("field_loan", "fieldLoan", "&mut i32"),
        ("pair_loan", "pairLoan", "&mut (i32,i32)"),
    ];
    for table in [declarations, types] {
        if table
            .as_object()
            .is_none_or(|map| map.len() != expected.len())
        {
            return Err("model registry disagrees with the interpreted Rust types".into());
        }
    }
    for (field, key, source) in expected {
        let wanted = json!({"source":source,"value":shape(&declarations[key]["model"])?});
        if types[field] != wanted {
            return Err(format!(
                "Rust model mismatch for {field}. Expected {wanted}, found {}",
                types[field]
            ));
        }
    }
    Ok(())
}

fn compare(root: &Path, name: &str, actual: &Value) -> Check<()> {
    let path = root.join("fixtures").join(format!("{name}.json"));
    if read(&path)? != *actual {
        return Err(format!(
            "{} differs from compiler input {name}",
            path.display()
        ));
    }
    Ok(())
}

fn spec(root: &Path, bindings: &Value, decl: &Value) -> Check<Targets> {
    models(decl, &bindings["models"])?;
    let mut targets = Targets::new();
    let mut calls = bindings["calls"].clone();
    for call in calls.as_array_mut().ok_or("expected compiler dispatch")? {
        let public = call["target"]
            .as_str()
            .ok_or("missing public name")?
            .to_owned();
        let concrete = call
            .as_object_mut()
            .and_then(|c| c.remove("definition"))
            .and_then(|v| v.as_str().map(str::to_owned))
            .ok_or("missing callee identity")?;
        if targets
            .insert(public.clone(), concrete.clone())
            .is_some_and(|t| t != concrete)
        {
            return Err(format!("conflicting targets for {public}"));
        }
    }
    compare(root, "dispatch", &calls)?;
    Ok(targets)
}

fn declarations(session: &Session, key: &str, raw: bool) -> Check<Value> {
    let mut cmd = cargo();
    cmd.current_dir(&session.root)
        .args(["run", "--locked", "--quiet", "-p", "svr-spec"]);
    if raw {
        cmd.args(["--features", "svr-borrow/raw"]);
    }
    let data = output(cmd.args(["--", key]))?;
    serde_json::from_str(&data).map_err(|e| e.to_string())
}

pub(crate) fn check_target(session: &Session, report: &Value) -> Check<bool> {
    let root = session.root.join("svr");
    let krate = report["crate"].as_str().ok_or("missing crate name")?;
    match krate {
        "svr_spec" => {
            spec(
                &root,
                &report["bindings"],
                &read(&root.join("fixtures/models.json"))?,
            )?;
        }
        "svr_borrow" if report["borrow"]["clients"].is_object() => {
            println!(
                "Checked both clients under {}",
                report["borrow"]["provider"]["definition"]
            );
            return Ok(true);
        }
        "svr_runtime" => compare(&root, "m2/owned", &report["program"])?,
        "svr_transform" => compare(&root, "transform/substitution", &report["program"])?,
        _ => return Ok(false),
    }
    println!("Checked {krate} against the reviewed Rust inputs");
    Ok(true)
}

pub(crate) fn extract(session: &Session) -> Check<()> {
    let root = session.root.join("svr");
    let out = root.join("out/driver");
    fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    for (package, name) in [("svr-runtime", "owned"), ("svr-transform", "substitution")] {
        let report = session.inspect(&["-p", package, "--lib"])?;
        write(&out.join(format!("{name}.json")), &report["program"])?;
        if !check_target(session, &report)? {
            return Err(format!("missing HIR for {package}"));
        }
    }
    let mut safe = Targets::new();
    let mut clients = None;
    for raw in [false, true] {
        let mode = if raw { "raw" } else { "safe" };
        let mut args = vec!["-p", "svr-spec", "--lib"];
        if raw {
            args.extend(["--features", "svr-borrow/raw"]);
        }
        let report = session.inspect(&args)?;
        let bindings = &report["bindings"];
        let mut borrow = vec!["-p", "svr-borrow", "--lib"];
        if raw {
            borrow.extend(["--features", "raw"]);
        }
        let client_report = session.inspect(&borrow)?;
        let body = &client_report["borrow"];
        write(
            &out.join(format!("{mode}.json")),
            &json!({"bindings":bindings,"borrow":body}),
        )?;
        let declarations = |key: &str| -> Check<Value> {
            let value = declarations(session, key, raw)?;
            write(&out.join(format!("{key}.json")), &value)?;
            compare(&root, key, &value)?;
            Ok(value)
        };
        let models = declarations("models")?;
        declarations("selectors")?;
        let targets = spec(&root, bindings, &models)?;
        let provider = targets
            .get("svr_borrow::larger_mut")
            .ok_or("missing borrow provider")?;
        if body["provider"]["kind"] != mode || body["provider"]["definition"] != *provider {
            return Err(format!(
                "Rust client and trait selected different {mode} providers"
            ));
        }
        if let Some(previous) = clients.replace(body["clients"].clone())
            && previous != body["clients"]
        {
            return Err("typed client operations changed across providers".into());
        }
        println!("Checked {mode} models, calls and client MIR with {provider}");
        if raw {
            let changed = targets
                .iter()
                .filter(|(k, v)| safe.get(*k) != Some(*v))
                .map(|(k, _)| k.as_str())
                .collect::<Vec<_>>();
            if changed != ["svr_borrow::larger_mut"] {
                return Err(format!("unexpected provider change {changed:?}"));
            }
        } else {
            safe = targets;
        }
    }
    Ok(())
}
