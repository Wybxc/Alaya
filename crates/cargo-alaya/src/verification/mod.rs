//! Construct verification obligations for every selected executable body.
mod clients;
mod collect;
mod inline;
mod predicates;
use crate::link::{self, Registry};
pub(crate) use collect::collect;

use crate::{
    Check,
    archive::{Publication, destination},
    diagnostics::{FunctionSite, ProofLocation, ProofLocations},
    library::Libraries,
    session::{Session, write},
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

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
        strict: bool,
        rejected: &mut Vec<String>,
    ) -> Check<Option<Self>> {
        let obligations = report["obligations"]
            .as_array()
            .ok_or("missing Rust obligations")?;
        let body = report["functions"]
            .as_array()
            .is_some_and(|fs| !fs.is_empty())
            .then(|| registry.close(report))
            .transpose()?;
        let explicit: BTreeSet<_> = obligations
            .iter()
            .filter(|o| o["contract"] == true || o["proof"] == true)
            .filter_map(|o| o["name"].as_str())
            .collect();
        let unsupported = obligations
            .iter()
            .filter(|o| o["status"] == "Unsupported")
            .map(|o| (o["name"].as_str().unwrap(), o["reason"].as_str().unwrap()))
            .chain(body.iter().flat_map(|b| {
                b.unsupported
                    .iter()
                    .map(|(label, why)| (*label, why.as_str()))
            }));
        // Keep per-function events and errors intact even for large targets.
        const PREVIEW: usize = 3;
        let mut skipped = 0;
        for (label, reason) in unsupported {
            session.function_status(report, label, "Unsupported", reason);
            if strict || explicit.contains(label) {
                rejected.push(format!("Unsupported {label} — {reason}"));
            } else {
                skipped += 1;
                if session.verbose || skipped <= PREVIEW {
                    session.status(format_args!("Unsupported {label} — {reason}"));
                }
            }
        }
        if !session.verbose && skipped > PREVIEW {
            let name = report["crate"].as_str().unwrap_or("target");
            session.status(format_args!(
                "{name} has {skipped} unsupported functions. Showing the first {PREVIEW}. Use -v to list all."
            ));
        }
        let Some(body) = body.filter(|b| !b.functions.is_empty()) else {
            return Ok(None);
        };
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

    /// Decode only errors attributed to an actual member of this graph.
    /// A host, archive or transport error is fatal for the whole target.
    fn failure(&self, session: &Session, error: &str) -> Option<(String, String)> {
        let (label, details) =
            if let Some((_, rest)) = error.split_once("contract verification failed for ") {
                rest.split_once('\n')?
            } else {
                let message = error.strip_prefix("invalid SVR program: ")?;
                self.body.sources.keys().find_map(|&label| {
                    Some((label, message.strip_prefix(label)?.strip_prefix(": ")?))
                })?
            };
        let origin = self.body.sources.get(label).copied()?;
        let detail = if details.contains("proof! at bb")
            || details.contains("unproved verification condition")
        {
            details.lines().take(96).collect::<Vec<_>>().join("\n")
        } else if let Some((_, text)) = details.split_once("omega could not prove the goal:") {
            text.lines().take(16).collect::<Vec<_>>().join("\n")
        } else {
            details.lines().take(8).collect::<Vec<_>>().join("\n")
        };
        let status = if error.contains("omega could not prove")
            || error.contains("open VC")
            || error.contains("unproved verification condition")
        {
            "Unproved"
        } else {
            "Failed"
        };
        session.function_status(origin, label, status, &detail);
        let mut message = format!(
            "contract verification failed for {label}\n{}",
            detail.trim()
        );
        if let Some(site) = FunctionSite::for_error(origin, label, &message) {
            message = site.diagnostic(&message);
        }
        Some((label.to_owned(), message))
    }

    pub(crate) fn check(
        &mut self,
        session: &Session,
        libraries: &mut Libraries,
        registry: &Registry<'_>,
        keep: bool,
        rejected: &mut Vec<String>,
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
        let file = session.scratch.join("program.json");
        let kind = report["target"]["kind"][0].as_str().unwrap_or("target");
        let root = session.scratch.parent().unwrap();
        let name = PathBuf::from(report["crate"].as_str().unwrap()).join(format!("{kind}.json"));
        let manifest = root.join("clients").join(&name);
        let proofs = manifest.with_extension("proofs.json");
        let clients = functions
            .iter()
            .any(|f| f["imports"].as_array().is_some_and(|v| !v.is_empty()));
        let hints = ((clients && libraries.build) || proofs.is_file()).then_some(proofs.as_path());
        let (mut data, result) = loop {
            let data = json!({"format":"svr/program/2","libraries":imports,"functions":functions});
            write(&file, &data)?;
            let error = match libraries.check_program(session, report, &file, hints) {
                Ok(text) => break (data, text),
                Err(e) => e,
            };
            let Some((label, message)) = self.failure(session, &error) else {
                return Err(error);
            };
            rejected.push(message);
            if !keep {
                return Ok(());
            }
            for blocked in link::without_provider(&mut functions, &label)? {
                let reason = format!("depends on unverified function {label}");
                session.function_status(
                    self.body.sources[blocked.as_str()],
                    &blocked,
                    "Unproved",
                    &reason,
                );
                session.status(format_args!("Unproved {blocked} — {reason}"));
            }
            if functions.is_empty() {
                return Ok(());
            }
            imports.retain(|(owner, _)| {
                functions.iter().any(|f| {
                    f["using"]
                        .as_array()
                        .is_some_and(|uses| uses.iter().any(|a| a[0] == **owner))
                })
            });
        };
        let result: Value = serde_json::from_str(&result)
            .map_err(|e| format!("invalid program verification report: {e}\n{result}"))?;
        let labels: Vec<_> = functions.iter().map(|f| &f["name"]).collect();
        if result["ok"] != true || result["checked"] != json!(labels) {
            return Err("Lean did not check every selected Rust body".into());
        }
        let evidence = result["evidence"]
            .as_array()
            .filter(|rows| rows.len() == labels.len())
            .ok_or("Lean did not certify every CFG")?;
        for (item, proof) in data["functions"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .zip(evidence)
        {
            if proof["identity"] != item["identity"]
                || proof["imports"] != item["imports"]
                || !proof["plan"]
                    .as_array()
                    .is_some_and(|rows| !rows.is_empty())
            {
                return Err("Lean certified a different Rust body or binding".into());
            }
            item["evidence"] = proof.clone();
        }
        for name in report["functions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| &f["name"])
        {
            let name = name.as_str().unwrap();
            if labels.iter().any(|label| *label == name) {
                let kind = if report["obligations"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|o| o["name"] == name && o["contract"] == true)
                {
                    "contract"
                } else {
                    "safety"
                };
                session.function_status(report, name, "Verified", kind);
                let replayed = result["reused"]
                    .as_array()
                    .is_some_and(|v| v.iter().any(|x| x == name));
                if replayed && session.json {
                    println!(
                        "{}",
                        json!({"reason":"svr-client-replay", "package_id":report["package_id"],
                        "target":report["target"], "name":name})
                    );
                }
                let detail = if replayed {
                    " (rechecked client proof)"
                } else {
                    ""
                };
                session.status(format_args!("Verified {kind} of {name}{detail}"));
            }
        }
        if libraries.build && rejected.is_empty() {
            let clients = clients::project(&data);
            libraries
                .outputs
                .stage(session, manifest, &clients, Publication::Clients)?;
            if result["proofs"]
                .as_object()
                .is_some_and(|p| !p.is_empty() || proofs.is_file())
            {
                libraries.outputs.stage(
                    session,
                    proofs,
                    &result["proofs"],
                    Publication::ClientProofs,
                )?;
            }
            libraries.outputs.stage(
                session,
                root.join("contracts").join(name),
                &data,
                Publication::Artifact,
            )?;
        }
        Ok(())
    }
}
