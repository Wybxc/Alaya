use crate::{Direction, Edge};
pub type Site = (usize, usize);
use crate::{Term, Ty};
use serde::{Deserialize, Serialize};

/// Linked means the verifier's own catalog, independently of which
/// names occur in the proof. Lists narrow the available context.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Access {
    Linked,
    #[serde(untagged)]
    Only(Vec<String>),
}

#[derive(Clone, Debug, Deserialize)]
pub struct Hint(
    pub String,
    pub Option<Access>,
    #[serde(default)] pub Vec<ProofExpr>,
    #[serde(skip)] pub Vec<Subproof>,
    // Per-premise hole locations are only for Rust diagnostics. They
    // never participate in the proof program or its replay identity.
    #[serde(skip)] pub Vec<(usize, Site)>,
);

impl Serialize for Hint {
    fn serialize<S: serde::Serializer>(&self, ser: S) -> Result<S::Ok, S::Error> {
        if !self.3.is_empty() {
            return Err(serde::ser::Error::custom("unattached local proof"));
        }
        if self.2.is_empty() {
            (&self.0, &self.1).serialize(ser)
        } else {
            (&self.0, &self.1, &self.2).serialize(ser)
        }
    }
}

// Diagnostic coordinates stay in the editor and never enter replay identity.
impl PartialEq for Hint {
    fn eq(&self, other: &Self) -> bool {
        (&self.0, &self.1, &self.2, &self.3) == (&other.0, &other.1, &other.2, &other.3)
    }
}
impl Eq for Hint {}

impl Default for Hint {
    fn default() -> Self {
        Self("auto".into(), None, vec![], vec![], vec![])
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

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Invocation(pub String, pub Vec<Ty>, pub Vec<Term>);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Split {
    Value(Term),
    Cover(
        Invocation,
        usize,
        #[serde(default, skip_serializing_if = "Option::is_none")] Option<Hint>,
    ),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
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
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arm(
    pub String,
    pub usize,
    pub Code,
    #[serde(default, skip_serializing_if = "Option::is_none")] pub Option<String>,
);

/// Pending local programs belong to the consuming instruction, never
/// to a sibling or to the whole declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Subproof(pub Site, pub Law, pub Box<Code>);

impl Code {
    fn hint_at(&self, at: Site) -> Option<&Hint> {
        let select = |site: &Site, hint: &Hint| *site == at && !hint.4.is_empty();
        match self {
            Self::Contract(s, h) | Self::Conclude(s, h) | Self::Ret(s, _, h) => {
                select(s, h).then_some(h)
            }
            Self::Restrict(_, _, next) | Self::Let(_, _, next) => next.hint_at(at),
            Self::Establish(s, _, _, h, next)
            | Self::Unpack(s, _, _, h, next)
            | Self::Invoke(s, _, _, h, next) => {
                select(s, h).then_some(h).or_else(|| next.hint_at(at))
            }
            Self::Local(_, _, body, next) | Self::Subproof(_, _, body, next) => {
                body.hint_at(at).or_else(|| next.hint_at(at))
            }
            Self::Eliminate(s, Split::Cover(_, _, Some(h)), _) if select(s, h) => Some(h),
            Self::Eliminate(_, _, arms) => arms.iter().find_map(|arm| arm.2.hint_at(at)),
            Self::Calc(_, rows) => rows.iter().find_map(|(s, _, h)| select(s, h).then_some(h)),
        }
    }

    /// A lexical mask applies to the facts introduced by the signature.
    /// Structural induction opens that telescope separately in every arm.
    pub fn restrict(self, at: Site, ids: Vec<String>, induction: bool) -> Self {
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

    pub fn attach(mut self) -> Self {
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

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Program(pub Site, pub Law, pub Code);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Book {
    pub format: String,
    pub module: String,
    pub exports: Vec<String>,
    pub programs: Vec<Program>,
}

impl Book {
    /// Locate a nested gap by the owning instruction, premise and binding
    /// order used by Lean's refinement pass. Never infer it from text.
    pub fn hole_site(&self, at: Site, premise: usize, index: usize) -> Option<Site> {
        let hint = self.programs.iter().find_map(|p| p.2.hint_at(at))?;
        hint.4
            .iter()
            .filter(|(i, _)| *i == premise)
            .nth(index)
            .map(|(_, s)| *s)
    }
}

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
pub struct Binder(pub String, pub Option<String>, pub Parameter);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Binding(pub String, pub Option<String>, pub Head, pub Vec<String>);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(deny_unknown_fields)]
pub struct ProofExpr {
    pub binders: Vec<Binder>,
    pub lets: Vec<Binding>,
    pub result: String,
}

impl Hint {
    pub fn projection(source: &str, path: &[bool]) -> Self {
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
            Some(Access::Only(vec![source.into()])),
            vec![term],
            vec![],
            vec![],
        )
    }
}
