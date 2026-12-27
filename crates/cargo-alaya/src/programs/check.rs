//! Compare compiler-selected inputs with the artifacts consumed by Lean.
use crate::{
    Check,
    session::{Session, cargo, output, read, write},
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::Path};

type Targets = BTreeMap<String, String>;

fn shape(m: &Value) -> Check<String> {
    let name = match m {
        Value::String(tag) => match tag.as_str() {
            "expr" => return Ok("expressions::model::ExprValue".into()),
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
                "alaya::spec::math::Loan<{}>",
                shape(&m["loan"]["value"])?
            ));
        }
        _ => return Err(format!("unexpected mathematical sort {m}")),
    };
    Ok(format!("alaya::spec::math::{name}"))
}

fn models(declarations: &Value, types: &Value) -> Check<()> {
    // The two signed widths share a sort. Check both sides of the projection.
    let expected = [
        ("integer", "integer", "i64"),
        ("word", "word", "i32"),
        ("index", "index", "usize"),
        ("tree", "tree", "expressions::simplifier::Expr"),
        ("boxed", "boxed", "Box<expressions::simplifier::Expr>"),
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

fn spec(root: &Path, report: &Value) -> Check<Targets> {
    let bindings = &report["bindings"];
    models(&report["models"], &bindings["models"])?;
    compare(root, "models", &report["models"])?;
    let mut targets = Targets::new();
    let mut selectors = json!({});
    let mut calls = bindings["calls"].clone();
    for call in calls.as_array_mut().ok_or("expected compiler dispatch")? {
        // These are the fields of the reviewed Lean record. Key them by
        // the resolved method and type, independently of iteration order.
        let key = match (call["method"].as_str(), call["implId"].as_str()) {
            (Some("select"), Some("contracts::selectors::First")) => "first",
            (Some("select"), Some("contracts::selectors::Larger")) => "larger",
            (Some("combine"), Some("contracts::selectors::Larger")) => "combine",
            _ => return Err("unexpected method and instance in dispatch".into()),
        };
        selectors[key] = call
            .as_object_mut()
            .and_then(|c| c.remove("contract"))
            .ok_or("missing typed method contract")?;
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
    compare(root, "selectors", &selectors)?;
    Ok(targets)
}

fn declarations(session: &Session, key: &str, raw: bool) -> Check<Value> {
    let mut cmd = cargo();
    cmd.current_dir(&session.root)
        .args(["run", "--locked", "--quiet", "-p", "contracts"]);
    if raw {
        cmd.args(["--features", "borrowing/raw"]);
    }
    let data = output(cmd.args(["--", key]))?;
    serde_json::from_str(&data).map_err(|e| e.to_string())
}

pub(crate) fn check_target(session: &Session, report: &Value) -> Check<bool> {
    let root = session.root.join("svr");
    let krate = report["crate"].as_str().ok_or("missing crate name")?;
    match report["adapter"].as_str().unwrap_or_default() {
        "contracts" => {
            spec(&root, report)?;
        }
        "borrowing" if report["borrow"]["clients"].is_object() => {
            session.status(format_args!(
                "Checked both clients under {}",
                report["borrow"]["provider"]["definition"]
            ));
            return Ok(true);
        }
        "expressions" if report["program"].is_object() => {
            compare(&root, "runtime/owned", &report["program"])?
        }
        "substitution" if report["program"].is_object() => {
            compare(&root, "transform/substitution", &report["program"])?
        }
        _ => return Ok(false),
    }
    session.status(format_args!(
        "Checked {krate} against the reviewed Rust inputs"
    ));
    Ok(true)
}

pub(crate) fn extract(session: &Session) -> Check<()> {
    let root = session.root.join("svr");
    let out = root.join("out/driver");
    fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    for (package, name) in [("expressions", "owned"), ("substitution", "substitution")] {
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
        let mut args = vec!["-p", "contracts", "--lib"];
        if raw {
            args.extend(["--features", "borrowing/raw"]);
        }
        let report = session.inspect(&args)?;
        let bindings = &report["bindings"];
        let mut borrow = vec!["-p", "borrowing", "--lib"];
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
        // Cross-check the Rust serializer only in this workspace experiment.
        // An ordinary library check never needs to run the exporter.
        declarations("models")?;
        declarations("selectors")?;
        let targets = spec(&root, &report)?;
        let provider = targets
            .get("borrowing::larger_mut")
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
            if changed != ["borrowing::larger_mut"] {
                return Err(format!("unexpected provider change {changed:?}"));
            }
        } else {
            safe = targets;
        }
    }
    Ok(())
}

pub(crate) fn contracts(session: &Session) -> Check<()> {
    output(crate::verify::lake(&session.root.join("svr")).args([
        "build",
        "Svr.Model.Visitors",
        "BorrowExperiment",
        "LimitProvider",
    ]))?;
    session.status("Verified model, trait and borrow provider theorems");
    Ok(())
}
