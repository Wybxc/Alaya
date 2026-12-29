//! Executable input and its link environment. Compiler identities are
//! deliberately absent from a projected client.
use crate::{
    certificate::{Receipt, Script},
    cfg::Body,
    contract::{Application, Signature},
    types::{Expr, Range},
    wire::Report,
};
use alaya_ir::program::Law;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::BTreeSet,
    ops::{Deref, DerefMut},
};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Function<A = Law> {
    pub name: String,
    pub inputs: Vec<Range>,
    pub outputs: Vec<Range>,
    pub locals: Vec<Range>,
    pub body: Body,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub using: Vec<Application<A>>,
    pub proofs: Vec<Script>,
}

impl<A> Function<A> {
    pub fn references(&mut self) -> Vec<&mut Expr> {
        crate::contract::references(self.requires.iter_mut().chain(&mut self.ensures))
    }
}

#[derive(Debug, Serialize)]
pub struct Linked<A = Law> {
    #[serde(flatten)]
    pub function: Function<A>,
    pub identity: String,
    pub imports: Vec<String>,
    pub evidence: Option<Receipt>,
}

impl<A> Deref for Linked<A> {
    type Target = Function<A>;
    fn deref(&self) -> &Self::Target {
        &self.function
    }
}

impl<A> DerefMut for Linked<A> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.function
    }
}

impl<A> Linked<A> {
    /// Resolve each associated use against the selected profile. Plain
    /// proof modules already carry the name of their public interface.
    pub fn resolve_laws(
        self,
        mut resolve: impl FnMut(A, &str) -> Result<Law, String>,
    ) -> Result<Linked, String> {
        let f = self.function;
        let mut using = Vec::with_capacity(f.using.len());
        for Application(owner, name, args, instance) in f.using {
            let law = instance.map(|a| resolve(a, &name)).transpose()?;
            using.push(Application(owner, name, args, law));
        }
        Ok(Linked {
            function: Function {
                name: f.name,
                inputs: f.inputs,
                outputs: f.outputs,
                locals: f.locals,
                body: f.body,
                requires: f.requires,
                ensures: f.ensures,
                using,
                proofs: f.proofs,
            },
            identity: self.identity,
            imports: self.imports,
            evidence: self.evidence,
        })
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
