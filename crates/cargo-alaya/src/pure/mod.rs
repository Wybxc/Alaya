//! Verification of annotated, finite Rust functions in any selected crate.
mod contract;
mod layout;
mod mir;

use crate::{
    Check,
    archive::Outputs,
    diagnostics::FunctionSite,
    library::home,
    session::{Session, output, write},
    verify::lake,
};
pub(crate) use mir::collect;
use serde_json::{Value, json};
use std::fs;

// Only this fixed command is compiled. All user input, including names,
// goes through the Lean data decoder.
const ENTRY: &str = r#"import Alaya.Program.Check
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
#alaya_program "program.json"
"#;

pub(crate) fn check(
    session: &Session,
    report: &Value,
    outputs: Option<&mut Outputs>,
) -> Check<bool> {
    let Some(functions) = report["functions"].as_array().filter(|fs| !fs.is_empty()) else {
        return Ok(false);
    };
    let root = home(session);
    output(lake(&root).args(["build", "Alaya.Program.Check"]))?;
    let checker = session.scratch.join("Check.lean");
    let data = json!({"format":"alaya/pure/1","functions":functions});
    write(&session.scratch.join("program.json"), &data)?;
    fs::write(&checker, ENTRY).map_err(|e| e.to_string())?;
    let result = output(lake(&root).args(["env", "lean"]).arg(&checker)).map_err(|e| {
        if let Some((_, details)) = e.split_once("contract verification failed for ") {
            let label = details.lines().next().unwrap_or_default();
            let detail = e
                .split_once("omega could not prove the goal:")
                .map(|(_, d)| {
                    d.lines()
                        .take_while(|line| !line.contains("Check.lean:"))
                        .take(16)
                        .collect::<Vec<_>>()
                        .join("\n")
                })
                .unwrap_or_else(|| {
                    details
                        .lines()
                        .skip(1)
                        .take(8)
                        .collect::<Vec<_>>()
                        .join("\n")
                });
            let message = format!(
                "contract verification failed for {label}\n{}",
                detail.trim()
            );
            return match FunctionSite::lookup(report, label) {
                Some(site) => site.diagnostic(&message),
                None => message,
            };
        }
        e
    })?;
    let result: Value = serde_json::from_str(&result)
        .map_err(|e| format!("invalid program verification report: {e}\n{result}"))?;
    let labels: Vec<_> = functions.iter().map(|f| &f["name"]).collect();
    if result["ok"] != true || result["checked"] != json!(labels) {
        return Err("Lean did not check every annotated function".into());
    }
    for name in labels {
        session.status(format_args!(
            "Verified contract of {}",
            name.as_str().unwrap()
        ));
    }
    if let Some(outputs) = outputs {
        let kind = report["target"]["kind"][0].as_str().unwrap_or("target");
        let dest = session
            .scratch
            .parent()
            .unwrap()
            .join("contracts")
            .join(report["crate"].as_str().unwrap())
            .join(format!("{kind}.json"));
        outputs.stage(session, dest, &data)?;
    }
    Ok(true)
}
