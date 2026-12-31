//! One rustc invocation. Compiler identities, source spans and unbound
//! references stay here until the linker constructs a portable program.
use crate::{cfg::Point, contract::PredicateSource, linking::ExtractedProcedure};
use alaya_ir::source::{BookSource, MathSource};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    path::PathBuf,
};

/// DefPathHash consists of the stable crate ID and the local definition hash.
/// It identifies a definition within the selected compilation, never a theorem.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefinitionId(u128);

impl DefinitionId {
    pub fn new(krate: u64, local: u64) -> Self {
        Self((u128::from(krate) << 64) | u128::from(local))
    }
}

impl fmt::Display for DefinitionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:032x}", self.0)
    }
}

impl Serialize for DefinitionId {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for DefinitionId {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        use serde::de::Error;
        let s = String::deserialize(de)?;
        if s.len() != 32
            || !s
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return Err(D::Error::custom(
                "expected a 32-digit lowercase rustc identity",
            ));
        }
        u128::from_str_radix(&s, 16)
            .map(Self)
            .map_err(D::Error::custom)
    }
}

/// None selects all bodies. An empty set selects descriptors only.
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractionRequest {
    pub dir: PathBuf,
    pub functions: Option<BTreeSet<DefinitionId>>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractedFunction {
    pub identity: DefinitionId,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub specialization: Vec<crate::types::TypeArgument>,
    pub function: ExtractedProcedure,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractedMath {
    pub identity: DefinitionId,
    #[serde(flatten)]
    pub source: MathSource,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionSite {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub text: String,
    pub inputs: Vec<String>,
}

pub use alaya_ir::source::SourceLocation;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofLocation {
    pub point: Point,
    #[serde(flatten)]
    pub source: SourceLocation,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Obligation {
    pub name: String,
    pub requested: crate::contract::Correctness,
    pub contract: bool,
    pub proof: bool,
    pub status: Status,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum Status {
    Pending,
    Unsupported { reason: String },
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Interpretation {
    MethodContracts,
    IntegerNewtype,
}

/// Typechecked observations. A declared model alone cannot authorize a rule.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
pub enum Declaration {
    Trait {
        #[serde(rename = "trait")]
        owner: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        interpretation: Option<Interpretation>,
    },
    Model {
        #[serde(rename = "trait")]
        owner: String,
        #[serde(rename = "type")]
        ty: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        value: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        interpretation: Option<Interpretation>,
    },
    Ownership {
        #[serde(rename = "trait")]
        owner: String,
        #[serde(rename = "type")]
        ty: String,
    },
    Contract {
        #[serde(rename = "trait")]
        owner: String,
        #[serde(rename = "type")]
        ty: String,
        interpretation: Interpretation,
        members: Vec<String>,
    },
}

impl Declaration {
    pub fn interpreted(&self) -> bool {
        match self {
            Self::Trait { interpretation, .. } | Self::Model { interpretation, .. } => {
                interpretation.is_some()
            }
            Self::Ownership { .. } => false,
            Self::Contract { .. } => true,
        }
    }
}

impl ExtractedProcedure {
    fn try_map_identities<E>(
        mut self,
        mut rename: impl FnMut(DefinitionId) -> Result<DefinitionId, E>,
    ) -> Result<Self, E> {
        self.body = self.body.try_map_calls(|t| t.rename(&mut rename))?;
        let mut predicate = |mut source: PredicateSource, _: usize| -> Result<_, E> {
            if let PredicateSource::Item { identity, .. } = &mut source {
                *identity = rename(*identity)?;
            }
            Ok(source)
        };
        self.contract = self.contract.try_map_predicates(&mut predicate)?;
        for (_, promise) in &mut self.operations {
            promise.contract = promise
                .contract
                .clone()
                .try_map_predicates(&mut predicate)?;
        }
        for site in &mut self.annotations.proofs {
            if let crate::annotation::Site::ApplySpec(_, _, _, callee, ..) = site {
                *callee = callee.clone().rename(&mut rename)?;
            }
        }
        Ok(self)
    }
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExtractionReport {
    #[serde(rename = "crate")]
    pub krate: String,
    pub test: bool,
    pub manifest_path: PathBuf,
    pub books: Vec<BookSource>,
    pub math: Vec<ExtractedMath>,
    pub declarations: Vec<Declaration>,
    pub obligations: Vec<Obligation>,
    pub functions: Vec<ExtractedFunction>,
    pub external_functions: BTreeMap<DefinitionId, String>,
    pub function_sites: BTreeMap<String, FunctionSite>,
    pub proof_sites: BTreeMap<String, Vec<ProofLocation>>,
}

impl ExtractionReport {
    fn local_ids(&self) -> impl Iterator<Item = DefinitionId> + '_ {
        self.functions
            .iter()
            .map(|f| f.identity)
            .chain(self.math.iter().map(|d| d.identity))
    }

    /// A test harness has a distinct crate hash. Compare modulo a bijection
    /// on local declarations, transporting every call and predicate reference
    /// along the same bijection. External identities must match exactly.
    pub fn same_inputs(&self, other: &Self) -> bool {
        if self.functions.len() != other.functions.len()
            || self.math.len() != other.math.len()
            || self.external_functions != other.external_functions
        {
            return false;
        }
        let renaming: BTreeMap<_, _> = self.local_ids().zip(other.local_ids()).collect();
        let targets: BTreeSet<_> = other.local_ids().collect();
        if renaming.len() != self.functions.len() + self.math.len()
            || targets.len() != renaming.len()
            || self
                .external_functions
                .keys()
                .any(|id| renaming.contains_key(id) || targets.contains(id))
        {
            return false;
        }
        let rename = |id| {
            if self.external_functions.contains_key(&id) {
                Ok(id)
            } else {
                renaming.get(&id).copied().ok_or(())
            }
        };
        self.krate == other.krate
            && self.manifest_path == other.manifest_path
            && self.books == other.books
            && self.definitions().eq(other.definitions())
            && self.declarations == other.declarations
            && self.obligations == other.obligations
            && self.function_sites == other.function_sites
            && self.proof_sites == other.proof_sites
            && self
                .functions
                .iter()
                .zip(&other.functions)
                .all(|(f, g)| f.specialization == g.specialization)
            && self.items().zip(other.items()).all(|(f, g)| {
                f.clone()
                    .try_map_identities(rename)
                    .is_ok_and(|mapped| mapped == *g)
            })
    }

    pub fn definitions(&self) -> impl Iterator<Item = &MathSource> {
        self.math.iter().map(|m| &m.source)
    }

    pub fn items(&self) -> impl Iterator<Item = &ExtractedProcedure> {
        self.functions.iter().map(|f| &f.function)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct MethodContract {
    pub trait_id: String,
    pub impl_id: String,
    pub members: Vec<alaya_ir::Definition>,
    pub footprint: String,
    pub inputs: Vec<usize>,
    pub ensures: alaya_ir::Definition,
}
