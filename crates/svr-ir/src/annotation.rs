//! Proof inputs are indexed by the original MIR location. A proof can
//! read an operand only after the verifier checks its visibility and access.
use crate::{
    cfg::{ImportSlot, Place, Point},
    contract::{Formula, Scalar},
};
use alaya_ir::program::Law;
use serde::{Deserialize, Serialize};

/// A rustc loan has a region. A copy or a projection through an existing
/// shared loan has a derived lifetime and carries no new compiler region.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Loan {
    pub id: usize,
    pub region: Option<usize>,
    pub issued: Point,
    pub activation: Option<Point>,
    pub ends: Vec<Point>,
}

/// Owner, theorem name, mathematical arguments and optional expected law.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LogicalApplication<A = Law>(pub String, pub String, pub Vec<Scalar>, pub Option<A>);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Mode {
    Auto,
    Hole,
}

alaya_ir::tagged! {
    /// Mathematical expressions over the places visible at a proof marker.
    /// Arithmetic in a proof uses unbounded integers.
    pub enum ProofTerm {
        "int" => Int(value: String),
        "read" => Read(place: Place),
        "add" => Add(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "sub" => Sub(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "mul" => Mul(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "eq" => Eq(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "ne" => Ne(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "lt" => Lt(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "le" => Le(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "and" => And(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "or" => Or(a: Box<ProofTerm>, b: Box<ProofTerm>),
    }
}

pub fn number(value: impl std::fmt::Display) -> ProofTerm {
    ProofTerm::Int(value.to_string())
}

alaya_ir::tagged! {
    pub enum Explicit {
        "spatial" => Spatial(formula: Formula<ProofTerm>),
        "theorem" => Theorem(owner: String, law: String, args: Vec<ProofTerm>, premises: Vec<ProofTerm>),
        "derive" => Derive(owner: String, law: String, args: Vec<Formula<ProofTerm>>, goal: Formula<ProofTerm>),
        "checkpoint" => Checkpoint(assertion: Application, rules: Vec<Member>),
        "invariant" => Invariant(formula: Formula<ProofTerm>),
        "decreases" => Decreases(rank: ProofTerm),
        "exact" => Exact(fact: ProofTerm),
        "rule" => Rule(name: String, args: Vec<ProofTerm>, premises: Vec<Option<ProofTerm>>),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum ProofExpression {
    Mode(Mode),
    Explicit(Explicit),
}

alaya_ir::tagged! {
    /// Program projections and ghost binders that can be passed to an
    /// Alaya definition. The assertion language lives in the proof module.
    pub enum Argument {
        "buffer" => Buffer(element: crate::types::RustType),
        "array" => Array(element: crate::types::RustType),
        "cells" => Cells(place: Place),
        "allocation" => Allocation(element: crate::types::RustType),
        "member" => Member(offset: u64, element: crate::types::RustType),
        "length" => Length(place: Place),
        "address_limit" => AddressLimit,
        "ghost" => Ghost(name: String),
        "result" => Result,
        "unwound" => Unwound,
        "result_or_zero" => ResultOrZero,
        "result_field_or_zero" => ResultFieldOrZero(index: usize),
        "result_field" => ResultField(index: usize),
        "final" => FinalValue(term: ProofTerm),
        "value" => Value(term: ProofTerm),
    }
}

pub type Member = (String, String);
pub type Application = (Member, Vec<Argument>);

alaya_ir::tagged! {
    pub enum Assertion {
        "contract" => Contract(binders: Vec<String>, pre: Application, post: Application),
        "invariant" => Invariant(binders: Vec<String>, inv: Application, rank: Option<Application>),
    }
}

impl Assertion {
    pub fn libraries(&self) -> impl Iterator<Item = &String> {
        let (f, other) = match self {
            Self::Contract(_, f, g) => (f, Some(g)),
            Self::Invariant(_, f, g) => (f, g.as_ref()),
        };
        std::iter::once(f).chain(other).map(|((owner, _), _)| owner)
    }
}

alaya_ir::tagged! {
    pub enum Site<Callee> {
        "assertion" => Assertion(site: Point, visible: Vec<Place>, assertion: Assertion, rules: Vec<Member>,
            steps: Vec<(Option<ProofTerm>, ProofExpression)>),
        "proof" => Proof(site: Point, visible: Vec<Place>, steps: Vec<(Option<ProofTerm>, ProofExpression)>),
        "apply_spec" => ApplySpec(site: Point, visible: Vec<Place>,
            steps: Vec<(Option<ProofTerm>, ProofExpression)>, callee: Callee,
            places: Vec<Place>, inputs: Vec<usize>, returned: Vec<usize>),
    }
}

pub type ProofSite = Site<ImportSlot>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Annotations<A = Law, Callee = ImportSlot> {
    /// Private rank of this implementation, in entry slots.
    pub decreases: Option<Scalar>,
    pub using: Vec<LogicalApplication<A>>,
    pub proofs: Vec<Site<Callee>>,
    pub loans: Vec<Loan>,
}

impl<A, C> Annotations<A, C> {
    /// The function contract is attached to its entry marker. Invariants
    /// and local proof steps do not change the published specification.
    pub fn predicate_contract(&self) -> Option<&Assertion> {
        self.proofs.iter().find_map(|site| match site {
            Site::Assertion(_, _, assertion @ Assertion::Contract(..), ..) => Some(assertion),
            _ => None,
        })
    }

    /// Include all referenced archives in linking, separate compilation
    /// and cache keys, even when a client uses only an inline BI theorem.
    pub fn libraries(&self) -> impl Iterator<Item = &String> {
        let local = self
            .proofs
            .iter()
            .flat_map(|s| match s {
                Site::Proof(_, _, steps)
                | Site::ApplySpec(_, _, steps, ..)
                | Site::Assertion(_, _, _, _, steps) => steps,
            })
            .flat_map(|(_, step)| {
                let (owner, rules): (Option<&String>, &[Member]) = match step {
                    ProofExpression::Explicit(
                        Explicit::Derive(owner, ..) | Explicit::Theorem(owner, ..),
                    ) => (Some(owner), &[]),
                    ProofExpression::Explicit(Explicit::Checkpoint(((owner, _), _), rules)) => {
                        (Some(owner), rules)
                    }
                    _ => (None, &[]),
                };
                owner.into_iter().chain(rules.iter().map(|r| &r.0))
            });
        let predicates = self
            .proofs
            .iter()
            .filter_map(|site| match site {
                Site::Assertion(_, _, p, rules, _) => {
                    Some(p.libraries().chain(rules.iter().map(|r| &r.0)))
                }
                _ => None,
            })
            .flatten();
        self.using
            .iter()
            .map(|a| &a.0)
            .chain(local)
            .chain(predicates)
    }
}
