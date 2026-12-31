//! Only a closed program can be submitted to Lean. Only a response
//! matching the whole submission can produce publishable client data.
use crate::{
    certificate::{Certificate, VerificationReceipt},
    cfg::Callee,
    contract::PublicInterface,
    linking::{Library, LinkedFunction, LinkedProcedure, LinkedProgram},
};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

pub const FORMAT: &str = "svr/program/28";

#[derive(Debug, Serialize)]
#[serde(transparent)]
pub struct VerificationInput<'a>(Program<'a, ()>);

#[derive(Debug, Serialize)]
struct Program<'a, Evidence> {
    format: &'static str,
    libraries: &'a [Library],
    functions: Vec<Submission<'a, Evidence>>,
}

#[derive(Debug, Serialize)]
struct Submission<'a, Evidence> {
    #[serde(flatten)]
    item: &'a LinkedFunction,
    evidence: Evidence,
}

#[derive(Serialize)]
pub struct Clients<'a> {
    format: &'static str,
    libraries: Vec<&'a Library>,
    clients: Vec<Client<'a>>,
}

#[derive(Serialize)]
struct Client<'a> {
    #[serde(flatten)]
    function: &'a LinkedProcedure,
    slots: &'a [PublicInterface],
}

#[derive(Debug, Serialize)]
#[serde(transparent)]
pub struct CertifiedProgram<'a>(Program<'a, &'a Certificate>);

impl LinkedProgram {
    pub fn input(&self) -> VerificationInput<'_> {
        VerificationInput(Program {
            format: FORMAT,
            libraries: &self.libraries,
            functions: self
                .functions
                .iter()
                .map(|item| Submission { item, evidence: () })
                .collect(),
        })
    }
}

impl PublicInterface {
    fn matches(&self, f: &LinkedProcedure, inferred: bool) -> bool {
        let predicate = f.annotations.predicate_contract();
        (!self.implicit_resources || (inferred && predicate.is_none()))
            && ((self.heap_budget.is_none() && self.allocation_bound.is_none())
                || self.implicit_resources
                || predicate.is_some())
            && self.predicate.as_ref() == predicate
            && if inferred {
                self.contract.correctness.covers(f.contract.correctness)
            } else {
                self.contract.correctness == f.contract.correctness
            }
            && self.signature == f.body.signature
            && self.contract.requires == f.contract.requires
            && ((inferred
                && predicate.is_none()
                && f.contract.requires.is_empty()
                && f.contract.ensures.is_empty())
                || self.contract.ensures == f.contract.ensures)
    }
}

impl<'a> VerificationInput<'a> {
    /// Consume a submission so failure cannot leave a partly certified graph.
    /// These checks establish transport consistency. Only Lean checks the VCs.
    pub fn bind(self, result: &'a VerificationReceipt) -> Result<CertifiedProgram<'a>, String> {
        let Program {
            format,
            libraries,
            functions,
        } = self.0;
        if functions.is_empty()
            || !result.ok
            || !functions
                .iter()
                .map(|s| &s.item.function.name)
                .eq(&result.checked)
        {
            return Err("Lean did not check every selected Rust body".into());
        }
        if result.evidence.len() != functions.len() {
            return Err("Lean did not certify every CFG".into());
        }
        // Slots inside a recursive component may point forward. The
        // identity and body of every entry are checked below.
        let exports: BTreeMap<_, _> = result
            .evidence
            .iter()
            .map(|proof| (proof.identity, &proof.public))
            .collect();
        let mut clients = BTreeSet::new();
        let mut certified = Vec::with_capacity(functions.len());
        for (submission, proof) in functions.into_iter().zip(&result.evidence) {
            let item = submission.item;
            let f = &item.function;
            if proof.requested != f.contract.correctness
                || proof.decreases != f.annotations.decreases
                || proof.identity != item.identity
                || proof.imports != item.imports
                || proof.slots.len() != item.imports.len()
                || proof
                    .slots
                    .iter()
                    .zip(&item.imports)
                    .any(|(slot, id)| match id {
                        Callee::Instance { .. } => true,
                        Callee::Formal { parameter } => !f
                            .operations
                            .iter()
                            .any(|(i, s)| i == parameter && s == slot),
                        Callee::Direct(key) | Callee::Apply { function: key, .. } => {
                            exports.get(key) != Some(&slot)
                        }
                    })
                || !proof.public.matches(f, true)
                || proof.plan.is_empty()
            {
                return Err("Lean certified a different Rust body or binding".into());
            }
            if !item.imports.is_empty() {
                clients.insert(&f.name);
            }
            if let Some(saved) = result.proofs.as_ref().and_then(|cache| cache.get(&f.name)) {
                let source = &saved.key.source;
                let signature = &saved.key.signature;
                let references = libraries
                    .iter()
                    .filter(|(name, _)| f.libraries().any(|a| a == name));
                if saved.proof.is_empty()
                    || source.body != f.body
                    || source.loans != f.annotations.loans
                    || source.proofs != f.annotations.proofs
                    || source.decreases != f.annotations.decreases
                    || signature.format != FORMAT
                    || !signature.contract.matches(f, false)
                    || signature.using != f.annotations.using
                    || !references.eq(&signature.libraries)
                    || signature.slots != proof.slots
                {
                    return Err(format!("invalid client proof binding for {}", f.name));
                }
            }
            certified.push(Submission {
                item,
                evidence: proof,
            });
        }
        if result.reused.iter().collect::<BTreeSet<_>>().len() != result.reused.len()
            || result
                .reused
                .iter()
                .chain(result.proofs.iter().flat_map(|p| p.keys()))
                .any(|key| !clients.contains(key))
        {
            return Err("invalid client proof coverage".into());
        }
        Ok(CertifiedProgram(Program {
            format,
            libraries,
            functions: certified,
        }))
    }
}

impl<'a> CertifiedProgram<'a> {
    /// Omit private definitions, compiler identities and source locations.
    /// Each remaining client sees only its own code and public import slots.
    pub fn clients(&self) -> Clients<'a> {
        let mut clients = Vec::new();
        let mut used = BTreeSet::new();
        for submission in &self.0.functions {
            let item = submission.item;
            if item.imports.is_empty() {
                continue;
            }
            let receipt = submission.evidence;
            used.extend(item.function.libraries());
            for slot in &receipt.slots {
                if let Some(predicate) = &slot.predicate {
                    used.extend(predicate.libraries());
                }
            }
            clients.push(Client {
                function: &item.function,
                slots: &receipt.slots,
            });
        }
        clients.sort_by_key(|c| &c.function.name);
        let libraries = self
            .0
            .libraries
            .iter()
            .filter(|lib| used.contains(&lib.0))
            .collect();
        Clients {
            format: FORMAT,
            libraries,
            clients,
        }
    }
}
