use crate::{Definition, Result, Term, Theorem, Ty};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Claim {
    format: String,
    pub name: String,
    pub definitions: Vec<Definition>,
    pub allowed: Vec<String>,
    pub params: usize,
    pub vars: Vec<Ty>,
    pub hypotheses: Vec<Term>,
    pub target: Term,
}

impl Claim {
    pub fn new(name: impl Into<String>, target: Term) -> Self {
        Self {
            format: "alaya/claim/1".into(),
            name: name.into(),
            target,
            definitions: vec![],
            allowed: vec![],
            params: 0,
            vars: vec![],
            hypotheses: vec![],
        }
    }
    /// Decode the verifier's request. The selected catalog is supplied
    /// separately when starting a proof and replaying its evidence.
    pub fn decode(input: &str) -> Result<Self> {
        let c: Self = serde_json::from_str(input).map_err(|e| e.to_string())?;
        if c.format != "alaya/claim/1" {
            return Err(format!("unknown claim format {}", c.format));
        }
        Ok(c)
    }

    pub fn using(mut self, ids: &[&str]) -> Self {
        self.allowed = ids.iter().map(|s| s.to_string()).collect();
        self
    }
    pub fn with(mut self, definition: Definition) -> Self {
        self.definitions.push(definition);
        self
    }
}
impl From<Theorem> for Claim {
    fn from(t: Theorem) -> Self {
        Self {
            params: t.params,
            ..Self::new(t.id, t.statement)
        }
    }
}

pub type StepId = usize;
pub type ScopeId = usize;
pub const ROOT: ScopeId = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Edge {
    Fn,
    Arg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Direction {
    Forward,
    Backward,
}

tagged! {
    #[derive(Hash)]
    /// Low-level operations of the independent checker. User strategies can
    /// expose a different vocabulary and share previously constructed nodes.
    pub enum Inference {
        "fact" => Fact(id: String, types: Vec<Ty>),
        "hyp" => Hyp(index: usize),
        "weaken" => Weaken(proof: StepId),
        "intro" => Intro(proof: StepId),
        "specialize" => Specialize(proof: StepId, args: Vec<Term>),
        "apply" => Apply(function: StepId, argument: StepId),
        "pair" => Pair(left: StepId, right: StepId),
        "first" => First(proof: StepId),
        "second" => Second(proof: StepId),
        "witness" => Witness(goal: Term, value: Term, proof: StepId),
        "casesExists" => CasesExists(existence: StepId, branch: StepId, result: Term),
        "refl" => Refl(term: Term),
        "symm" => Symm(proof: StepId),
        "trans" => Trans(left: StepId, right: StepId),
        "congr" => Congr(functions: StepId, arguments: StepId),
        "funext" => Funext(proof: StepId),
        "rewrite" => Rewrite(proof: StepId, direction: Direction, path: Vec<Edge>, before: Term, after: Term),
        "transport" => Transport(equality: StepId, proof: StepId),
        "convert" => Convert(goal: Term, proof: StepId, fuel: usize),
        "beta" => Beta(proof: StepId, fuel: usize),
        "unfold" => Unfold(id: String, goal: Term, proof: StepId),
    }
}

/// An extension of an earlier scope. The parent precedes the tag in
/// `alaya/certificate/1`, so the tag selects the type of the third field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofScope {
    Variable(ScopeId, Ty),
    Assume(ScopeId, Term),
}

impl Serialize for ProofScope {
    fn serialize<S: serde::Serializer>(&self, ser: S) -> std::result::Result<S::Ok, S::Error> {
        match self {
            Self::Variable(parent, ty) => (parent, "var", ty).serialize(ser),
            Self::Assume(parent, fact) => (parent, "assume", fact).serialize(ser),
        }
    }
}

impl<'de> Deserialize<'de> for ProofScope {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> std::result::Result<Self, D::Error> {
        struct Read;
        impl<'de> serde::de::Visitor<'de> for Read {
            type Value = ProofScope;

            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                write!(
                    f,
                    "a parent, scope kind and corresponding type or proposition"
                )
            }

            fn visit_seq<A: serde::de::SeqAccess<'de>>(
                self,
                mut seq: A,
            ) -> std::result::Result<ProofScope, A::Error> {
                use serde::de::Error;
                let parent = seq
                    .next_element()?
                    .ok_or_else(|| A::Error::invalid_length(0, &self))?;
                let tag: String = seq
                    .next_element()?
                    .ok_or_else(|| A::Error::invalid_length(1, &self))?;
                let missing = || A::Error::invalid_length(2, &self);
                let scope = match tag.as_str() {
                    "var" => ProofScope::Variable(parent, seq.next_element()?.ok_or_else(missing)?),
                    "assume" => {
                        ProofScope::Assume(parent, seq.next_element()?.ok_or_else(missing)?)
                    }
                    _ => return Err(A::Error::unknown_variant(&tag, &["var", "assume"])),
                };
                if seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                    return Err(A::Error::invalid_length(4, &self));
                }
                Ok(scope)
            }
        }
        de.deserialize_tuple(3, Read)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    format: String,
    pub scopes: Vec<ProofScope>,
    pub steps: Vec<(ScopeId, Inference)>,
    pub conclusion: StepId,
}

impl Certificate {
    pub fn decode(s: &str) -> Result<Self> {
        let c: Self = serde_json::from_str(s).map_err(|e| e.to_string())?;
        if c.format != "alaya/certificate/1" {
            return Err(format!("unknown certificate format {}", c.format));
        }
        Ok(c)
    }
    /// All rule names in the file, including unused intermediate lemmas.
    pub fn references(&self) -> std::collections::BTreeSet<&str> {
        self.steps
            .iter()
            .filter_map(|(_, r)| {
                if let Inference::Fact(id, _) = r {
                    Some(id.as_str())
                } else {
                    None
                }
            })
            .collect()
    }
    /// Direct references reachable from the conclusion. This inspects the
    /// graph only. Independent validation still checks every submitted step.
    pub fn dependencies(&self) -> Result<std::collections::BTreeSet<&str>> {
        use Inference::*;
        if self.conclusion >= self.steps.len() {
            return Err("unknown conclusion".into());
        }
        let mut used = std::collections::BTreeSet::new();
        let mut live = vec![false; self.steps.len()];
        live[self.conclusion] = true;
        for (i, (_, rule)) in self.steps.iter().enumerate().rev() {
            if !live[i] {
                continue;
            }
            let mut need = |j: &usize| -> Result<()> {
                if *j >= i {
                    return Err(format!("step {i} references nonpreceding step {j}"));
                }
                live[*j] = true;
                Ok(())
            };
            match rule {
                Fact(name, _) => {
                    used.insert(name.as_str());
                }
                Hyp(_) | Refl(_) => {}
                Weaken(p)
                | Intro(p)
                | Specialize(p, _)
                | First(p)
                | Second(p)
                | Witness(_, _, p)
                | Symm(p)
                | Funext(p)
                | Rewrite(p, ..)
                | Convert(_, p, _)
                | Beta(p, _)
                | Unfold(_, _, p) => need(p)?,
                Apply(a, b)
                | Pair(a, b)
                | CasesExists(a, b, _)
                | Trans(a, b)
                | Congr(a, b)
                | Transport(a, b) => {
                    need(a)?;
                    need(b)?;
                }
            }
        }
        Ok(used)
    }
}

/// Forward reasoning. Step IDs can be reused in any later step in scope.
#[derive(Default)]
pub struct Builder {
    scopes: Vec<ProofScope>,
    steps: Vec<(ScopeId, Inference)>,
}
impl Builder {
    pub fn checkpoint(&self) -> (usize, usize) {
        (self.scopes.len(), self.steps.len())
    }
    pub fn rollback(&mut self, (scopes, steps): (usize, usize)) {
        self.scopes.truncate(scopes);
        self.steps.truncate(steps);
    }
    pub fn variable(&mut self, parent: ScopeId, ty: Ty) -> ScopeId {
        self.scopes.push(ProofScope::Variable(parent, ty));
        self.scopes.len()
    }
    pub fn assume(&mut self, parent: ScopeId, p: Term) -> ScopeId {
        self.scopes.push(ProofScope::Assume(parent, p));
        self.scopes.len()
    }
    pub fn step(&mut self, scope: ScopeId, rule: Inference) -> StepId {
        let id = self.steps.len();
        self.steps.push((scope, rule));
        id
    }
    pub fn instantiate(
        &mut self,
        scope: ScopeId,
        rule: &Theorem,
        types: Vec<Ty>,
        args: Vec<Term>,
    ) -> Result<StepId> {
        rule.instantiate(&types, &args)?;
        let id = self.step(scope, Inference::Fact(rule.id.clone(), types));
        Ok(if args.is_empty() {
            id
        } else {
            self.step(scope, Inference::Specialize(id, args))
        })
    }
    pub fn finish(self, conclusion: StepId) -> Certificate {
        Certificate {
            format: "alaya/certificate/1".into(),
            scopes: self.scopes,
            steps: self.steps,
            conclusion,
        }
    }
}
