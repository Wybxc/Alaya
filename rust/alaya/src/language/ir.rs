use crate::{Catalog, Term, Ty};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Deserialize)]
pub struct Profile {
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

/// Linked means the verifier's own catalog, independently of which
/// names occur in the proof. Lists narrow the available context.
#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Access {
    Linked,
    #[serde(untagged)]
    Only(Vec<String>),
}

#[derive(Clone, Debug, Serialize)]
pub struct Hint(
    pub String,
    pub Option<Access>,
    #[serde(skip_serializing_if = "Vec::is_empty")] pub Vec<crate::language::ProofExpr>,
    #[serde(skip_serializing_if = "Vec::is_empty")] pub(crate) Vec<Subproof>,
);

impl Default for Hint {
    fn default() -> Self {
        Self("auto".into(), None, vec![], vec![])
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Law {
    pub id: String,
    pub params: usize,
    pub args: Vec<(String, Ty)>,
    pub requires: Vec<(String, Term)>,
    pub result: Option<Ty>,
    pub ensures: Term,
    pub decreases: Option<usize>,
}

impl Law {
    pub fn goal(&self) -> Term {
        let mut p = self.ensures.clone();
        if let Some(ty) = &self.result {
            p = Term::exists(ty.clone(), p);
        }
        p
    }

    pub fn statement(&self) -> Term {
        let mut p = self.goal();
        for (_, req) in self.requires.iter().rev() {
            p = Term::imp(req.clone(), p);
        }
        for (_, ty) in self.args.iter().rev() {
            p = Term::all(ty.clone(), p);
        }
        p
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct Invocation(pub String, pub Vec<Ty>, pub Vec<Term>);

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Split {
    Value(Term),
    Cover(
        Invocation,
        usize,
        #[serde(skip_serializing_if = "Option::is_none")] Option<Hint>,
    ),
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Code {
    Contract(Site, Hint),
    Restrict(Site, Vec<String>, Box<Code>),
    Conclude(Site, Hint),
    Ret(Site, Option<Term>, Hint),
    Let(Site, Term, Box<Code>),
    Establish(Site, String, Term, Hint, Box<Code>),
    Unpack(Site, String, Term, Hint, Box<Code>),
    Invoke(Site, String, Invocation, Hint, Box<Code>),
    Local(Site, Law, Box<Code>, Box<Code>),
    Subproof(Site, Law, Box<Code>, Box<Code>),
    Eliminate(Site, Split, Vec<Arm>),
    Calc(Site, Vec<(Site, Term, Hint)>),
}

/// The optional last component names the premise supplied by the
/// eliminator. The premise itself is reconstructed, never serialized.
#[derive(Clone, Debug, Serialize)]
pub struct Arm(
    pub String,
    pub usize,
    pub Code,
    #[serde(skip_serializing_if = "Option::is_none")] pub Option<String>,
);

/// Pending local programs belong to the consuming instruction, never
/// to a sibling or to the whole declaration.
#[derive(Clone, Debug, Serialize)]
pub(crate) struct Subproof(pub Site, pub Law, pub Box<Code>);

impl Code {
    /// A lexical mask applies to the facts introduced by the signature.
    /// Structural induction opens that telescope separately in every arm.
    pub(crate) fn restrict(self, at: Site, ids: Vec<String>, induction: bool) -> Self {
        match self {
            Self::Eliminate(s, split @ Split::Value(_), arms) if induction => {
                let arms = arms
                    .into_iter()
                    .map(|Arm(tag, n, code, name)| {
                        Arm(
                            tag,
                            n,
                            Self::Restrict(at, ids.clone(), Box::new(code)),
                            name,
                        )
                    })
                    .collect();
                Self::Eliminate(s, split, arms)
            }
            body => Self::Restrict(at, ids, Box::new(body)),
        }
    }

    pub(crate) fn attach(mut self) -> Self {
        let mut pending = vec![];
        match &mut self {
            Self::Contract(_, h)
            | Self::Conclude(_, h)
            | Self::Ret(_, _, h)
            | Self::Establish(_, _, _, h, _)
            | Self::Unpack(_, _, _, h, _)
            | Self::Invoke(_, _, _, h, _)
            | Self::Eliminate(_, Split::Cover(_, _, Some(h)), _) => pending.append(&mut h.3),
            Self::Calc(_, lines) => {
                for (_, _, h) in lines {
                    pending.append(&mut h.3);
                }
            }
            _ => {}
        }
        pending
            .into_iter()
            .rev()
            .fold(self, |next, Subproof(site, law, body)| {
                Self::Subproof(site, law, body, Box::new(next))
            })
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct Program(pub Site, pub Law, pub Code);

#[derive(Clone, Debug, Serialize)]
pub struct Book {
    pub format: &'static str,
    pub module: String,
    pub exports: Vec<String>,
    pub programs: Vec<Program>,
}
