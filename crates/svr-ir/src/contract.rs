//! Mathematical values and propositions over the input and output slots.
//! There are no Rust dereferences or proof instructions in a contract.
use crate::{extraction::DefinitionId, types::Signature};
use alaya_ir::Definition;
use serde::{Deserialize, Serialize};

alaya_ir::tagged! {
    pub enum Scalar {
        "int" => Int(value: String),
        "slot" => Slot(index: usize),
        "add" => Add(a: Box<Scalar>, b: Box<Scalar>),
        "sub" => Sub(a: Box<Scalar>, b: Box<Scalar>),
        "mul" => Mul(a: Box<Scalar>, b: Box<Scalar>),
        "eq" => Eq(a: Box<Scalar>, b: Box<Scalar>),
        "ne" => Ne(a: Box<Scalar>, b: Box<Scalar>),
        "lt" => Lt(a: Box<Scalar>, b: Box<Scalar>),
        "le" => Le(a: Box<Scalar>, b: Box<Scalar>),
        "and" => And(a: Box<Scalar>, b: Box<Scalar>),
        "or" => Or(a: Box<Scalar>, b: Box<Scalar>),
    }
}

alaya_ir::tagged! {
    /// The same assertion tree occurs at public boundaries and MIR markers.
    /// An address operand must be a single resolved slot or a visible place.
    pub enum Formula<T> {
        "emp" => Emp,
        "pure" => Pure(proposition: T),
        "own" => Own(place: T),
        "points_to" => PointsTo(place: T, value: T),
        "exists_at" => ExistsAt(place: T, body: Box<Formula<T>>),
        "sep" => Sep(left: Box<Formula<T>>, right: Box<Formula<T>>),
        "either" => Either(left: Box<Formula<T>>, right: Box<Formula<T>>),
    }
}

/// A local or external factory is always selected by its rustc identity.
/// A trait can supply its own mathematical definitions directly.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase", deny_unknown_fields)]
pub enum PredicateSource {
    Item {
        identity: DefinitionId,
        path: String,
    },
    Inline(Predicate),
}

/// The last definition is the predicate, preceded by its dependencies.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Predicate(pub Vec<Definition>);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Clause<P = Predicate> {
    // At proposition level and/or combine clauses. In scalar arguments
    // they denote the corresponding machine operations.
    Logical(Logical<P>),
    Scalar(Scalar),
}

alaya_ir::tagged! {
    pub enum Logical<P> {
        "spatial" => Spatial(formula: Formula<Scalar>),
        "predicate" => Predicate(source: P, args: Vec<Scalar>),
        "not" => Not(term: Box<Clause<P>>),
        "and" => And(a: Box<Clause<P>>, b: Box<Clause<P>>),
        "or" => Or(a: Box<Clause<P>>, b: Box<Clause<P>>),
        "iff" => Iff(a: Box<Clause<P>>, b: Box<Clause<P>>),
    }
}

pub type ExtractedClause = Clause<PredicateSource>;

impl<P> Clause<P> {
    pub fn into_scalar(self) -> Result<Scalar, String> {
        match self {
            Self::Scalar(s) => Ok(s),
            Self::Logical(_) => Err("expected a scalar, found a proposition".into()),
        }
    }

    pub fn visit_predicates(&self, visit: &mut impl FnMut(&P)) {
        use Logical::*;
        match self {
            Self::Scalar(_) | Self::Logical(Spatial(_)) => (),
            Self::Logical(Predicate(source, _)) => visit(source),
            Self::Logical(Not(a)) => a.visit_predicates(visit),
            Self::Logical(And(a, b) | Or(a, b) | Iff(a, b)) => {
                a.visit_predicates(visit);
                b.visit_predicates(visit);
            }
        }
    }
}

impl<P> Clause<P> {
    fn try_map_predicates<Q, E>(
        self,
        bind: &mut impl FnMut(P, usize) -> Result<Q, E>,
    ) -> Result<Clause<Q>, E> {
        use Logical::*;
        let logic = match self {
            Self::Scalar(s) => return Ok(Clause::Scalar(s)),
            Self::Logical(logic) => logic,
        };
        let mut sub = |c: Box<Self>| c.try_map_predicates(bind).map(Box::new);
        Ok(Clause::Logical(match logic {
            Spatial(view) => Spatial(view),
            Predicate(p, args) => Predicate(bind(p, args.len())?, args),
            Not(a) => Not(sub(a)?),
            And(a, b) => And(sub(a)?, sub(b)?),
            Or(a, b) => Or(sub(a)?, sub(b)?),
            Iff(a, b) => Iff(sub(a)?, sub(b)?),
        }))
    }
}

/// A procedure requests a minimum guarantee. An interface records the
/// guarantee available to clients after checking the body.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Correctness {
    #[default]
    Partial,
    Total,
}

impl Correctness {
    pub fn covers(self, requested: Self) -> bool {
        self == Self::Total || requested == Self::Partial
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Contract<P = Predicate> {
    pub correctness: Correctness,
    pub requires: Vec<Clause<P>>,
    pub ensures: Vec<Clause<P>>,
}

impl<P> Contract<P> {
    pub fn try_map_predicates<Q, E>(
        self,
        mut bind: impl FnMut(P, usize) -> Result<Q, E>,
    ) -> Result<Contract<Q>, E> {
        let mut resolve = |c: Clause<P>| c.try_map_predicates(&mut bind);
        Ok(Contract {
            correctness: self.correctness,
            requires: self
                .requires
                .into_iter()
                .map(&mut resolve)
                .collect::<Result<_, _>>()?,
            ensures: self
                .ensures
                .into_iter()
                .map(resolve)
                .collect::<Result<_, _>>()?,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PublicInterface<P = Predicate> {
    pub signature: Signature,
    /// Absent preserves the live allocation map, zero permits retirement.
    /// Positive bounds account for heap growth and fresh identities.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub heap_budget: Option<usize>,
    /// Upper bound on fresh allocation identities, including stack and
    /// retired blocks. Absence makes no promise about identity usage.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allocation_bound: Option<usize>,
    /// Reconstruct the resource family from the ABI even when no
    /// predicate is named and all allocations are private.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub implicit_resources: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub predicate: Option<crate::annotation::Assertion>,
    #[serde(flatten)]
    pub contract: Contract<P>,
}
