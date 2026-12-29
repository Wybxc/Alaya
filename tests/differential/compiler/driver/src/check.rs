//! Compare compiler-selected inputs with the artifacts consumed by Lean.
use crate::Observation;
use cargo_alaya::{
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
    if read::<Value>(&path)? != *actual {
        return Err(format!(
            "{} differs from compiler input {name}",
            path.display()
        ));
    }
    Ok(())
}

fn spec(root: &Path, calls: &Value) -> Check<Targets> {
    let mut targets = Targets::new();
    let mut selectors = json!({});
    let mut calls = calls.clone();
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

fn inspect(root: &Path, workspace: &str, package: &str, raw: bool) -> Check<Observation> {
    let manifest = root.join(workspace).join("Cargo.toml");
    let mut args = vec![
        "--locked",
        "--manifest-path",
        manifest.to_str().ok_or("invalid manifest path")?,
        "-p",
        package,
        "--lib",
    ];
    if raw {
        args.extend(["--features", "raw"]);
    }
    let args = args.into_iter().map(String::from).collect::<Vec<_>>();
    let session = Session::new(&args)?;
    let reports = session.inspect_with_observations(&args)?;
    let [(unit, observation)] = reports
        .try_into()
        .map_err(|_| format!("expected one selected library for {package}"))?;
    let formal = serde_json::to_value(&unit.extraction).map_err(|e| e.to_string())?;
    if unit.krate != package.replace('-', "_")
        || ["models", "types", "calls", "program", "borrow"]
            .iter()
            .any(|key| formal.get(key).is_some())
    {
        return Err(format!("observer contaminated formal report for {package}"));
    }
    Ok(observation)
}

fn declarations(root: &Path, key: &str, raw: bool) -> Check<Value> {
    let mut cmd = cargo();
    cmd.current_dir(root.join("tests"))
        .args(["run", "--locked", "--quiet", "-p", "model-export"]);
    if raw {
        cmd.args(["--features", "raw"]);
    }
    let data = output(cmd.args(["--", key]))?;
    serde_json::from_str(&data).map_err(|e| e.to_string())
}

fn registry(root: &Path) -> Check<Value> {
    let Observation::Registry {
        models: declarations,
        types,
    } = inspect(root, "tests", "model-registry", false)?
    else {
        return Err("missing registry observation".into());
    };
    models(&declarations, &types)?;
    compare(
        &root.join("tests/differential/compiler"),
        "models",
        &declarations,
    )?;
    Ok(types)
}

fn program(root: &Path, package: &str) -> Check<Value> {
    let key = match package {
        "expressions" => "runtime/owned",
        "substitution" => "transform/substitution",
        _ => return Err(format!("unknown test program {package}")),
    };
    let Observation::Program(program) = inspect(root, "experiments", package, false)? else {
        return Err("missing program observation".into());
    };
    compare(
        &root.join("experiments/expression-transforms"),
        key,
        &program,
    )?;
    println!("Checked {package} against its Rust source");
    Ok(program)
}

pub(crate) fn check_target(root: &Path, package: &str) -> Check<()> {
    match package {
        "contracts" => {
            let Observation::Contracts(calls) = inspect(root, "examples", package, false)? else {
                return Err("missing contract observation".into());
            };
            spec(&root.join("tests/differential/compiler"), &calls)?;
        }
        "model-registry" => {
            registry(root)?;
        }
        _ => {
            program(root, package)?;
        }
    }
    Ok(())
}

pub(crate) fn extract(repo: &Path) -> Check<()> {
    let root = repo.join("tests/differential/compiler");
    let out = repo.join("target/compiler-probe");
    fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    for (package, name) in [("expressions", "owned"), ("substitution", "substitution")] {
        let report = program(repo, package)?;
        write(&out.join(format!("{name}.json")), &report)?;
    }
    let model = registry(repo)?;
    let mut safe = Targets::new();
    let mut clients = None;
    for raw in [false, true] {
        let mode = if raw { "raw" } else { "safe" };
        let Observation::Contracts(calls) = inspect(repo, "examples", "contracts", raw)? else {
            return Err("missing contract observation".into());
        };
        let bindings = json!({"models":model, "calls":calls});
        let Observation::Borrow(body) = inspect(repo, "examples", "borrowing", raw)? else {
            return Err("missing borrow observation".into());
        };
        write(
            &out.join(format!("{mode}.json")),
            &json!({"bindings":bindings,"borrow":body}),
        )?;
        let declarations = |key: &str| -> Check<Value> {
            let value = declarations(repo, key, raw)?;
            write(&out.join(format!("{key}.json")), &value)?;
            compare(&root, key, &value)?;
            Ok(value)
        };
        // Cross-check the Rust serializer only in this workspace experiment.
        // An ordinary library check never needs to run the exporter.
        declarations("models")?;
        declarations("selectors")?;
        let targets = spec(&root, &calls)?;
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
