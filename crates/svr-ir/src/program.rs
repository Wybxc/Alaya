//! Executable input and its link environment. Compiler identities are
//! deliberately absent from a projected client.
use crate::{
    certificate::{Receipt, Script},
    cfg::Body,
    contract::{Application, Signature},
    types::{Expr, Range},
    wire::Report,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::BTreeSet,
    ops::{Deref, DerefMut},
};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Function {
    pub name: String,
    pub inputs: Vec<Range>,
    pub outputs: Vec<Range>,
    pub locals: Vec<Range>,
    pub body: Body,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub using: Vec<Application>,
    pub proofs: Vec<Script>,
}

impl Function {
    pub fn references(&mut self) -> Vec<&mut Expr> {
        crate::contract::references(self.requires.iter_mut().chain(&mut self.ensures))
    }
}

#[derive(Debug, Serialize)]
pub struct Linked {
    #[serde(flatten)]
    pub function: Function,
    pub identity: String,
    pub imports: Vec<String>,
    pub evidence: Option<Receipt>,
}

impl Deref for Linked {
    type Target = Function;
    fn deref(&self) -> &Function {
        &self.function
    }
}

impl DerefMut for Linked {
    fn deref_mut(&mut self) -> &mut Function {
        &mut self.function
    }
}

/// Proof library archives have their own protocol and are checked by Alaya.
pub type Library = (String, Value);

#[derive(Debug, Serialize)]
pub struct Program {
    format: &'static str,
    pub libraries: Vec<Library>,
    pub functions: Vec<Linked>,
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
    function: &'a Function,
    slots: &'a [Signature],
}

impl Program {
    pub fn new(libraries: Vec<Library>, functions: Vec<Linked>) -> Self {
        Self {
            format: crate::wire::FORMAT,
            libraries,
            functions,
        }
    }

    /// Check coverage and binding before a single receipt is attached.
    /// A newly inferred postcondition need not coincide with the source clauses.
    pub fn attach(&mut self, result: &mut Report) -> Result<(), String> {
        if !result.ok || !self.functions.iter().map(|f| &f.name).eq(&result.checked) {
            return Err("Lean did not check every selected Rust body".into());
        }
        if result.evidence.len() != self.functions.len() {
            return Err("Lean did not certify every CFG".into());
        }
        for (item, proof) in self.functions.iter().zip(&result.evidence) {
            if proof.identity != item.identity
                || proof.imports != item.imports
                || proof.slots.len() != item.imports.len()
                || proof.plan.is_empty()
            {
                return Err("Lean certified a different Rust body or binding".into());
            }
        }
        for (item, proof) in self.functions.iter_mut().zip(result.evidence.drain(..)) {
            item.evidence = Some(proof);
        }
        Ok(())
    }

    /// Keep only contracts visible to clients and the libraries they use.
    pub fn clients(&self) -> Result<Clients<'_>, String> {
        let mut clients = Vec::new();
        let mut used = BTreeSet::new();
        for item in &self.functions {
            if item.imports.is_empty() {
                continue;
            }
            let receipt = item.evidence.as_ref().ok_or("missing client evidence")?;
            used.extend(item.using.iter().map(|use_| &use_.0));
            clients.push(Client {
                function: &item.function,
                slots: &receipt.slots,
            });
        }
        clients.sort_by_key(|c| &c.function.name);
        let libraries = self
            .libraries
            .iter()
            .filter(|lib| used.contains(&lib.0))
            .collect();
        Ok(Clients {
            format: self.format,
            libraries,
            clients,
        })
    }
}
