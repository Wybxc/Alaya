//! Mathematical declarations and the profile shared with proof programs.
//! Only the supplied catalog, its registered constructors and lexical
//! binders participate in mathematical name resolution.
use crate::logic::{Scope, argument, error, message};
use crate::{Catalog, Definition, Result, Theorem};
use serde::Deserialize;
use syn::{ItemFn, ReturnType, Stmt};

#[derive(Debug, Clone, Deserialize)]
pub struct Profile {
    /// Authority for this name and its denotation stays with the verifier.
    pub interpretation: String,
    pub catalog: Catalog,
    pub families: Vec<Family>,
    pub covers: Vec<Cover>,
    pub composition: Vec<CompositionRule>,
}

/// Relation heads guide elaboration. The checker grants access independently.
#[derive(Debug, Clone, Deserialize)]
pub struct CompositionRule {
    pub left: String,
    pub right: String,
    pub result: String,
    pub rule: String,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Cover {
    pub id: String,
    pub premises: usize,
    pub cases: Vec<(String, usize)>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Family {
    pub id: String,
    pub cases: Vec<Constructor>,
    pub principle: String,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Constructor {
    pub id: String,
    pub label: String,
    pub fields: usize,
    pub recursive: Vec<usize>,
}

pub type Site = (usize, usize);

impl Profile {
    /// A catalog without extra induction, elimination or calculation syntax.
    pub fn new(catalog: Catalog) -> Self {
        Self {
            interpretation: String::new(),
            catalog,
            families: vec![],
            covers: vec![],
            composition: vec![],
        }
    }

    /// Read one pure declaration in the same scope as a proof signature.
    pub fn definition(&self, id: &str, source: &str) -> Result<Definition> {
        let f: ItemFn = syn::parse_str(source).map_err(message)?;
        let sig = &f.sig;
        if !f.attrs.is_empty() {
            return Err(error(&f, "unexpected declaration attributes"));
        }
        let mut scope = Scope {
            profile: self,
            params: vec![],
            vars: vec![],
        };
        scope.signature(sig)?;
        for input in &sig.inputs {
            let (name, ty) = argument(input)?;
            scope.push(name, scope.ty(ty)?)?;
        }
        let ReturnType::Type(_, ty) = &sig.output else {
            return Err(error(sig, "missing mathematical return type"));
        };
        let [Stmt::Expr(expr, None)] = f.block.stmts.as_slice() else {
            return Err(error(&f.block, "expected one mathematical expression"));
        };
        let result = scope.ty(ty)?;
        let (_, body) = scope.value(expr, Some(&result))?;
        Ok(Definition::new(
            id,
            scope.params.len(),
            scope.vars.into_iter().map(|(_, t)| t).collect(),
            result,
            body,
        ))
    }

    /// Close a proposition over its mathematical arguments in declaration order.
    pub fn goal(&self, id: &str, source: &str) -> Result<Theorem> {
        self.definition(id, source)?.into_theorem()
    }
}
