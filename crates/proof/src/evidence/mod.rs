//! A proof expression is a scoped Rust expression with shared subproofs.
//! Only the Lean side turns the named bindings into a derivation.

use crate::{Obligation, Profile, Requests, calls::Context, logic::Scope, lower::message};
use alaya::{Direction, Edge, Result, Term, Ty};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use syn::{Expr, Item, LitStr, Token, parse::Parse};

mod calculation;
mod inline;
mod parse;
mod print;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Parameter {
    Arbitrary(Ty),
    Assume(Term),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Head {
    Premise(usize),
    LocalFact(String),
    Rule(String, Vec<Ty>),
    Lift,
    Introduce,
    Specialize(Vec<Term>),
    ModusPonens,
    Both,
    Left,
    Right,
    Witness(Term, Term),
    Eliminate(Term),
    Refl(Term),
    Symm,
    Trans,
    Congr,
    Funext,
    Rewrite(Direction, Vec<Edge>, Term, Term),
    Transport,
    Change(Term, usize),
    Normalize(usize),
    Unfold(String, Term),
    Hole(Option<Term>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Binder(String, Option<String>, Parameter);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Binding(String, Option<String>, Head, Vec<String>);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(deny_unknown_fields)]
pub struct ProofExpr {
    binders: Vec<Binder>,
    lets: Vec<Binding>,
    result: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Bundle {
    format: String,
    expressions: Vec<(String, ProofExpr)>,
}

const VERSION: &str = "svr/expressions/1";

// A quoted file is always interpreted against an independently provided
// list of open obligations. It has no declarations or import permissions.
fn job<'a>(requests: &'a Requests, id: &str) -> Result<&'a Obligation> {
    let mut jobs = requests
        .plans
        .iter()
        .flat_map(|p| &p.jobs)
        .filter(|j| j.claim.name == id);
    let one = jobs
        .next()
        .ok_or_else(|| format!("no such obligation {id}"))?;
    if jobs.next().is_some() {
        return Err(format!("ambiguous obligation {id}"));
    }
    Ok(one)
}

#[derive(Clone, Default)]
struct Names {
    // The closest variable and assumption come first, independently.
    vars: Vec<String>,
    facts: Vec<String>,
}

impl Names {
    fn root(job: &Obligation) -> Self {
        Self {
            vars: (0..job.claim.vars.len()).map(|i| format!("x{i}")).collect(),
            facts: (0..job.claim.hypotheses.len())
                .map(|i| format!("h{i}"))
                .collect(),
        }
    }

    fn extend(&self, name: String, binder: &Parameter) -> Self {
        let mut next = self.clone();
        match binder {
            Parameter::Arbitrary(_) => next.vars.insert(0, name),
            Parameter::Assume(_) => next.facts.insert(0, name),
        }
        next
    }
}

pub fn print_proofs(requests: &Requests, data: &str) -> Result<String> {
    let bundle: Bundle = serde_json::from_str(data).map_err(|e| e.to_string())?;
    if bundle.format != VERSION {
        return Err("wrong expression version".into());
    }
    let mut text = String::from("#[svr_proof::module]\npub mod quoted {\n");
    for (id, proof) in bundle.expressions {
        for line in print::proof(job(requests, &id)?, &proof)?.lines() {
            if !line.is_empty() {
                text.push_str("    ");
                text.push_str(line);
            }
            text.push('\n');
        }
    }
    text.push_str("}\n");
    Ok(text)
}

struct Entry {
    id: LitStr,
    expr: Expr,
}

impl Parse for Entry {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let id = input.parse()?;
        input.parse::<Token![,]>()?;
        let expr = input.parse()?;
        if !input.is_empty() {
            return Err(input.error("unexpected text after proof expression"));
        }
        Ok(Self { id, expr })
    }
}

pub fn parse_proofs(requests: &Requests, text: &str) -> Result<String> {
    let file = syn::parse_file(text).map_err(message)?;
    if !file.attrs.is_empty() || file.shebang.is_some() {
        return Err("unexpected proof-file header".into());
    }
    let mut bundle = Bundle {
        format: VERSION.into(),
        expressions: vec![],
    };
    let mut seen = BTreeSet::new();
    let [Item::Mod(module)] = file.items.as_slice() else {
        return Err("expected one quoted module".into());
    };
    if module.ident != "quoted"
        || module.unsafety.is_some()
        || module.attrs.len() != 1
        || !matches!(&module.attrs[0].meta, syn::Meta::Path(p) if crate::logic::path(p).ok().as_deref() == Some("svr_proof.module"))
    {
        return Err("expected #[svr_proof::module] mod quoted".into());
    }
    let (_, items) = module.content.as_ref().ok_or("missing proof expressions")?;
    for item in items {
        let Item::Macro(m) = item else {
            return Err("expected proof! invocation".into());
        };
        if !m.mac.path.is_ident("proof") || !m.attrs.is_empty() || m.ident.is_some() {
            return Err("expected proof!(obligation, expression)".into());
        }
        let Entry { id, expr } = m.mac.parse_body().map_err(message)?;
        let id = id.value();
        if !seen.insert(id.clone()) {
            return Err(format!("duplicate proof of {id}"));
        }
        let j = job(requests, &id)?;
        let names = Names::root(j);
        let mut profile = Profile {
            catalog: requests.catalog.clone(),
            families: vec![],
            covers: vec![],
            composition: vec![],
        };
        for def in &j.claim.definitions {
            profile.catalog.declare(def)?;
        }
        let scope = Scope {
            profile: &profile,
            params: (0..j.claim.params).map(|i| format!("T{i}")).collect(),
            vars: names
                .vars
                .iter()
                .cloned()
                .zip(j.claim.vars.iter().cloned())
                .rev()
                .collect(),
        };
        let ctx = Context {
            scope,
            imports: &[],
            laws: vec![],
            facts: Default::default(),
            result: None,
            current: String::new(),
            explicit: false,
        };
        let term = ctx
            .proof_expression(&expr, names.facts)
            .map_err(|e| format!("{id}: {e}"))?;
        bundle.expressions.push((id, term));
    }
    serde_json::to_string(&bundle).map_err(|e| e.to_string())
}

impl ProofExpr {
    pub(crate) fn local(name: String) -> Self {
        Self {
            binders: vec![],
            lets: vec![Binding(
                "result".into(),
                None,
                Head::LocalFact(name),
                vec![],
            )],
            result: "result".into(),
        }
    }
}

impl Context<'_> {
    pub(crate) fn proof_expression(&self, e: &Expr, facts: Vec<String>) -> Result<ProofExpr> {
        let names = Names {
            vars: self.scope.vars.iter().rev().map(|v| v.0.clone()).collect(),
            facts,
        };
        let (term, blocks) = parse::parse(self, names, e, None)?;
        if !blocks.is_empty() {
            return Err("a structured block needs an enclosing proof program".into());
        }
        Ok(term)
    }
}

impl crate::Hint {
    pub(crate) fn projection(source: &str, path: &[bool]) -> Self {
        let mut term = ProofExpr {
            result: "root".into(),
            lets: vec![Binding(
                "root".into(),
                None,
                Head::LocalFact(source.into()),
                vec![],
            )],
            binders: vec![],
        };
        for (i, right) in path.iter().enumerate() {
            let name = format!("part{i}");
            let op = if *right { Head::Right } else { Head::Left };
            term.lets
                .push(Binding(name.clone(), None, op, vec![term.result]));
            term.result = name;
        }
        Self(
            "auto".into(),
            Some(crate::Access::Only(vec![source.into()])),
            vec![term],
            vec![],
        )
    }

    pub(crate) fn add(&mut self, ctx: &Context<'_>, e: &Expr) -> Result<()> {
        self.add_at(ctx, e, None)
    }
    pub(crate) fn add_at(
        &mut self,
        ctx: &Context<'_>,
        e: &Expr,
        expected: Option<&Term>,
    ) -> Result<()> {
        let (term, blocks) = parse::parse(ctx, Names::default(), e, expected)?;
        if ctx.explicit && self.1.is_none() {
            self.1 = Some(crate::Access::Linked);
        }
        self.2.push(term);
        self.3.extend(blocks);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
