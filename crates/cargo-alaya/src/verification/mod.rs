//! Construct verification obligations for every selected executable body.
use svr_ir::{
    certificate::VerificationReceipt,
    contract::Correctness,
    extraction::{FunctionSite, Status},
    linking::LinkedProgram,
};
mod predicates;
use crate::link::{self, Registry};

use crate::TargetReport;
use crate::{
    Check,
    archive::{Publication, destination},
    diagnostics::{ProofLocation, ProofLocations, SiteExt},
    library::Libraries,
    session::{Session, write},
};
use alaya::{archive::Archive, language::required_law};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};

pub(crate) struct Program<'a> {
    pub report: &'a TargetReport,
    body: link::Bundle<'a>,
    imports: BTreeMap<String, PathBuf>,
}

impl<'a> Program<'a> {
    pub(crate) fn read(
        session: &Session,
        registry: &Registry<'a>,
        report: &'a TargetReport,
        strict: bool,
        rejected: &mut Vec<String>,
    ) -> Check<Option<Self>> {
        let body = (!report.functions.is_empty()).then(|| registry.close(report));
        let explicit: BTreeSet<_> = report
            .obligations
            .iter()
            .filter(|o| o.contract || o.proof)
            .map(|o| o.name.as_str())
            .collect();
        let unsupported = report
            .obligations
            .iter()
            .filter_map(|o| match &o.status {
                Status::Pending => None,
                Status::Unsupported { reason } => Some((o.name.as_str(), reason.as_str())),
            })
            .chain(body.iter().flat_map(|b| {
                b.unsupported
                    .iter()
                    .map(|(label, why)| (label.as_str(), why.as_str()))
            }));
        // Keep per-function events and errors intact even for large targets.
        const PREVIEW: usize = 3;
        let mut skipped = 0;
        for (label, reason) in unsupported {
            session.function_status(report, label, "Unsupported", reason, None);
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
            let name = &report.krate;
            session.status(format_args!(
                "{name} has {skipped} unsupported functions. Showing the first {PREVIEW}. Use -v to list all."
            ));
        }
        let Some(body) = body.filter(|b| !b.functions.is_empty()) else {
            return Ok(None);
        };
        let mut imports = BTreeMap::new();
        for f in &body.functions {
            for owner in f.function.libraries() {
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
    ) -> (&'a TargetReport, String) {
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
                self.body.sources.keys().find_map(|label| {
                    Some((
                        label.as_str(),
                        message.strip_prefix(label.as_str())?.strip_prefix(": ")?,
                    ))
                })?
            };
        let origin = self.body.sources.get(label).copied()?;
        let detail = if session.verbose {
            details.to_owned()
        } else if let Some((context, goal)) = details.split_once("\n⊢ ") {
            // A single unfolded spatial hypothesis may exceed the usual
            // diagnostic limit. Keep the conclusion visible as well.
            let summary = |text: &str| {
                let lines = text.lines().take(13).collect::<Vec<_>>();
                if lines.len() > 12 {
                    format!("{}\n…", lines[..12].join("\n"))
                } else {
                    text.to_owned()
                }
            };
            format!("{}\n⊢ {}", summary(context), summary(goal))
        } else if details.starts_with("recursive calls need ") {
            // Preserve the recursive obligation above any arithmetic counterexample.
            details.lines().take(18).collect::<Vec<_>>().join("\n")
        } else if details.contains("operation contract")
            || details.contains("proof! at bb")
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
        session.function_status(origin, label, status, &detail, None);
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
        let mut functions = Vec::with_capacity(self.body.functions.len());
        let profile = std::cell::LazyCell::new(|| libraries.program_profile(session, report));
        let selected_profile = || profile.as_ref().map_err(Clone::clone);
        for item in &self.body.functions {
            functions.push(item.function.clone().link(
                item.identity,
                |source, count| predicates::bind(source, count, registry, selected_profile),
                |selected, name| required_law(&selected, selected_profile()?, name),
            )?);
        }
        let mut imports = Vec::new();
        for (name, path) in &self.imports {
            let bytes = libraries.outputs.read(path)?;
            let archive: Archive =
                serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
            imports.push((name.clone(), archive));
        }
        let file = session.scratch.join("program.json");
        let kind = report.kind();
        let root = session.scratch.parent().unwrap();
        let name = PathBuf::from(&report.krate).join(format!("{kind}.json"));
        let manifest = root.join("clients").join(&name);
        let proofs = manifest.with_extension("proofs.json");
        let clients = functions.iter().any(|f| !f.imports.is_empty());
        let hints = ((clients && libraries.build) || proofs.is_file()).then_some(proofs.as_path());
        let mut data = LinkedProgram::new(imports, functions)?;
        let result = loop {
            write(&file, &data.input())?;
            let error = match libraries.check_program(session, report, &file, hints) {
                Ok(text) => break text,
                Err(e) => e,
            };
            let Some((label, message)) = self.failure(session, &error) else {
                return Err(error);
            };
            rejected.push(message);
            if !keep {
                return Ok(());
            }
            for blocked in data.without_provider(&label)? {
                let reason = format!("depends on unverified function {label}");
                session.function_status(
                    self.body.sources[blocked.as_str()],
                    &blocked,
                    "Unproved",
                    &reason,
                    None,
                );
                session.status(format_args!("Unproved {blocked} — {reason}"));
            }
            if data.functions().is_empty() {
                return Ok(());
            }
        };
        let result: VerificationReceipt = serde_json::from_str(&result)
            .map_err(|e| format!("invalid program verification report: {e}"))?;
        let data = data.input().bind(&result)?;
        for obligation in &report.obligations {
            let name = obligation.name.as_str();
            if let Some(index) = result.checked.iter().position(|label| label == name) {
                let established = result.evidence[index].public.contract.correctness;
                let kind = if obligation.contract {
                    "contract"
                } else {
                    "safety"
                };
                session.function_status(report, name, "Verified", kind, Some(established));
                let guarantee = match (obligation.requested, established) {
                    (_, Correctness::Partial) => "WP",
                    (Correctness::Total, Correctness::Total) => "TWP",
                    (Correctness::Partial, Correctness::Total) => "TWP inferred",
                };
                let replayed = result.reused.iter().any(|x| x == name);
                if replayed && session.json {
                    println!(
                        "{}",
                        json!({"reason":"svr-client-replay", "package_id":report.package_id,
                        "target":report.target, "name":name})
                    );
                }
                let detail = if replayed {
                    " (rechecked client proof)"
                } else {
                    ""
                };
                let scope = report
                    .functions
                    .iter()
                    .find(|f| f.function.name == name)
                    .filter(|f| !f.specialization.is_empty())
                    .map(|f| {
                        let args = f
                            .specialization
                            .iter()
                            .map(|a| format!("{} = {}", a.name, a.model))
                            .collect::<Vec<_>>()
                            .join(", ");
                        format!(" for {args}")
                    })
                    .unwrap_or_default();
                let exits = if result.evidence[index].public.signature.may_unwind {
                    " (normal and unwind exits)"
                } else {
                    ""
                };
                session.status(format_args!(
                    "Verified {kind} of {name}{detail} [{guarantee}]{scope}{exits}"
                ));
            }
        }
        if libraries.build && rejected.is_empty() {
            let clients = data.clients();
            libraries
                .outputs
                .stage(session, manifest, &clients, Publication::Clients)?;
            if let Some(saved) = &result.proofs
                && (!saved.is_empty() || proofs.is_file())
            {
                libraries
                    .outputs
                    .stage(session, proofs, saved, Publication::ClientProofs)?;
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
