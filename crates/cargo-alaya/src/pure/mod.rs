//! Verification of annotated, finite Rust functions in any selected crate.
mod contract;
mod layout;
mod link;
mod mir;
mod model;
pub(crate) use model::is_integer_newtype;
mod predicates;

pub(crate) use link::{Registry, missing_crates};

use crate::{
    Check,
    archive::destination,
    diagnostics::{FunctionSite, ProofLocation, ProofLocations},
    library::Libraries,
    session::{Session, write},
};
pub(crate) use mir::collect;
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::PathBuf};

pub(crate) struct Program<'a> {
    pub report: &'a Value,
    body: link::Bundle<'a>,
    imports: BTreeMap<String, PathBuf>,
}

impl<'a> Program<'a> {
    pub(crate) fn read(
        session: &Session,
        registry: &Registry<'a>,
        report: &'a Value,
    ) -> Check<Option<Self>> {
        if report["functions"]
            .as_array()
            .is_none_or(|fs| fs.is_empty())
        {
            return Ok(None);
        }
        let body = registry.close(report)?;
        let mut imports = BTreeMap::new();
        for f in &body.functions {
            for application in f["using"]
                .as_array()
                .ok_or("missing theorem applications")?
            {
                let owner = application[0].as_str().ok_or("missing proof module")?;
                let (krate, path) = owner.split_once("::").ok_or("missing module owner")?;
                imports.insert(
                    owner.to_owned(),
                    destination(&session.artifacts(), krate, path)?,
                );
            }
        }
        Ok(Some(Self {
            report,
            body,
            imports,
        }))
    }

    pub(crate) fn dependencies(&self) -> impl Iterator<Item = PathBuf> + '_ {
        self.imports.values().cloned()
    }

    pub(crate) fn diagnostic(
        &self,
        locations: &ProofLocations<'a>,
        error: String,
    ) -> (&'a Value, String) {
        if let Some((owner, detail)) = error
            .strip_prefix("in program library ")
            .and_then(|e| e.split_once('\n'))
            && let Some(location) = self.imports.get(owner).and_then(|path| locations.get(path))
        {
            return ProofLocation::dependency(locations, &location.imports, detail)
                .unwrap_or_else(|| location.error(detail));
        }
        let target = error
            .split_once("contract verification failed for ")
            .and_then(|(_, details)| details.lines().next())
            .and_then(|label| self.body.sources.get(label).copied())
            .unwrap_or(self.report);
        (target, error)
    }

    pub(crate) fn check(
        &mut self,
        session: &Session,
        libraries: &mut Libraries,
        registry: &Registry<'_>,
    ) -> Check<()> {
        let report = self.report;
        let mut functions = std::mem::take(&mut self.body.functions);
        let catalog = std::cell::OnceCell::new();
        let mut profile = || {
            catalog
                .get_or_init(|| libraries.program_profile(session, report))
                .as_ref()
                .map_err(Clone::clone)
        };
        for f in &mut functions {
            let label = f["name"].as_str().ok_or("missing function name")?;
            let origin = self.body.sources[label];
            for reference in predicates::references(f)? {
                reference.bind(origin, registry, profile()?)?;
            }
            for application in f["using"]
                .as_array_mut()
                .ok_or("missing theorem applications")?
            {
                if application[3].is_null() {
                    continue;
                }
                let selected: alaya::language::Associated =
                    serde_json::from_value(application[3].take())
                        .map_err(|e| format!("invalid associated law: {e}"))?;
                let name = application[1].as_str().ok_or("missing law name")?;
                application[3] = json!(selected.required(profile()?, name)?);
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
                    let origin = self.body.sources.get(label).copied().unwrap_or(report);
                    return match FunctionSite::lookup(origin, label) {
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
        for name in report["functions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| &f["name"])
        {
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
            libraries.outputs.stage(session, dest, &data, true)?;
        }
        Ok(())
    }
}
