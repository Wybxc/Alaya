//! Verification of annotated, finite Rust functions in any selected crate.
mod contract;
mod layout;
mod mir;

use crate::{
    Check,
    archive::destination,
    diagnostics::FunctionSite,
    library::Libraries,
    session::{Session, write},
};
pub(crate) use mir::collect;
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::PathBuf};

pub(crate) struct Program<'a> {
    pub report: &'a Value,
    functions: &'a [Value],
    imports: BTreeMap<&'a str, PathBuf>,
}

impl<'a> Program<'a> {
    pub(crate) fn read(session: &Session, report: &'a Value) -> Check<Option<Self>> {
        let Some(functions) = report["functions"].as_array().filter(|fs| !fs.is_empty()) else {
            return Ok(None);
        };
        let mut imports = BTreeMap::new();
        for f in functions {
            for application in f["using"]
                .as_array()
                .ok_or("missing theorem applications")?
            {
                let owner = application[0].as_str().ok_or("missing proof module")?;
                let (krate, path) = owner.split_once("::").ok_or("missing module owner")?;
                imports.insert(owner, destination(&session.artifacts(), krate, path)?);
            }
        }
        Ok(Some(Self {
            report,
            functions,
            imports,
        }))
    }

    pub(crate) fn dependencies(&self) -> impl Iterator<Item = PathBuf> + '_ {
        self.imports.values().cloned()
    }

    pub(crate) fn check(&self, session: &Session, libraries: &mut Libraries) -> Check<()> {
        let report = self.report;
        let mut functions = self.functions.to_vec();
        let mut profile = None;
        for f in &mut functions {
            for application in f["using"]
                .as_array_mut()
                .ok_or("missing theorem applications")?
            {
                if application[3].is_null() {
                    continue;
                }
                if profile.is_none() {
                    profile = Some(libraries.program_profile(session, report)?);
                }
                let selected: alaya::language::Associated =
                    serde_json::from_value(application[3].take())
                        .map_err(|e| format!("invalid associated law: {e}"))?;
                let name = application[1].as_str().ok_or("missing law name")?;
                application[3] = json!(selected.required(profile.as_ref().unwrap(), name)?);
            }
        }
        let mut imports = Vec::new();
        for (name, path) in &self.imports {
            let bytes = libraries.outputs.read(path)?;
            let archive: Value =
                serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
            imports.push((name, archive));
        }
        let data = json!({"format":"alaya/pure/1","libraries":imports,"functions":functions});
        let file = session.scratch.join("program.json");
        write(&file, &data)?;
        let result = libraries
            .check_program(session, report, &file)
            .map_err(|e| {
                if let Some((_, details)) = e.split_once("contract verification failed for ") {
                    let label = details.lines().next().unwrap_or_default();
                    let detail = e
                        .split_once("omega could not prove the goal:")
                        .map(|(_, d)| d.lines().take(16).collect::<Vec<_>>().join("\n"))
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
        if libraries.build {
            let kind = report["target"]["kind"][0].as_str().unwrap_or("target");
            let dest = session
                .scratch
                .parent()
                .unwrap()
                .join("contracts")
                .join(report["crate"].as_str().unwrap())
                .join(format!("{kind}.json"));
            libraries.outputs.stage(session, dest, &data)?;
        }
        Ok(())
    }
}
