use crate::{Definition, Result, Term, Ty};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Theorem {
    pub id: String,
    pub params: usize,
    pub statement: Term,
}

impl Theorem {
    pub fn instantiate(&self, types: &[Ty], args: &[Term]) -> Result<Term> {
        if types.len() != self.params {
            return Err(format!(
                "{} expects {} type arguments",
                self.id, self.params
            ));
        }
        self.statement.instantiate(types)?.specialize(args)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Constructor {
    pub id: String,
    pub arity: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Constant {
    pub id: String,
    pub params: usize,
    #[serde(rename = "type")]
    pub ty: Ty,
}

/// A description of the available syntax, without any implementation or proof.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Catalog {
    format: String,
    pub types: Vec<Constructor>,
    pub constants: Vec<Constant>,
    pub rules: Vec<Theorem>,
}

impl Catalog {
    /// This snapshot is checked against the live Lean catalog by the integration tests.
    pub fn standard() -> Self {
        Self::decode(include_str!("../catalog.json")).expect("invalid bundled catalog")
    }
    pub fn decode(input: &str) -> Result<Self> {
        let db: Self = serde_json::from_str(input).map_err(|e| e.to_string())?;
        if db.format != "alaya/catalog/1" {
            return Err(format!("unknown catalog format {}", db.format));
        }
        Ok(db)
    }
    pub fn theorem(&self, id: &str) -> Result<&Theorem> {
        let mut found = self.rules.iter().filter(|f| f.id == id);
        let theorem = found
            .next()
            .ok_or_else(|| format!("unknown theorem {id}"))?;
        if found.next().is_some() {
            return Err(format!("ambiguous theorem {id}"));
        }
        Ok(theorem)
    }
    pub fn check_type(&self, n: usize, ty: &Ty) -> Result<()> {
        match ty {
            Ty::Prop => Ok(()),
            Ty::Param(i) if *i < n => Ok(()),
            Ty::Param(i) => Err(format!("unknown type parameter {i}")),
            Ty::Con(id, ts) => {
                let c = self
                    .types
                    .iter()
                    .find(|c| c.id == *id)
                    .ok_or_else(|| format!("unknown type {id}"))?;
                if ts.len() != c.arity {
                    return Err(format!("wrong arity for {id}"));
                }
                ts.iter().try_for_each(|x| self.check_type(n, x))
            }
            Ty::Arrow(a, b) => {
                self.check_type(n, a)?;
                self.check_type(n, b)
            }
        }
    }
    /// Client-side feedback for strategies. Lean independently checks all inputs again.
    pub fn infer(&self, params: usize, vars: &[Ty], term: &Term) -> Result<Ty> {
        match term {
            Term::Var(i) => vars
                .get(*i)
                .cloned()
                .ok_or_else(|| format!("unbound variable {i}")),
            Term::Const(id, ts) => {
                let c = self
                    .constants
                    .iter()
                    .find(|c| c.id == *id)
                    .ok_or_else(|| format!("unknown constant {id}"))?;
                if ts.len() != c.params {
                    return Err(format!("wrong type arity for {id}"));
                }
                for t in ts {
                    self.check_type(params, t)?;
                }
                c.ty.instantiate(ts)
            }
            Term::Lam(a, t) => {
                self.check_type(params, a)?;
                let mut extended = vec![a.clone()];
                extended.extend_from_slice(vars);
                Ok(a.clone().arrow(self.infer(params, &extended, t)?))
            }
            Term::App(f, x) => {
                let Ty::Arrow(dom, cod) = self.infer(params, vars, f)? else {
                    return Err("expected a function".into());
                };
                let ty = self.infer(params, vars, x)?;
                if *dom != ty {
                    return Err(format!("expected {dom:?}, got {ty:?}"));
                }
                Ok(*cod)
            }
        }
    }
    pub(crate) fn check_signature(&self, c: &Constant) -> Result<()> {
        if self.constants.iter().any(|d| d.id == c.id) {
            return Err(format!("duplicate constant {}", c.id));
        }
        self.check_type(c.params, &c.ty)
    }
    pub fn declare(&mut self, f: &Definition) -> Result<()> {
        let signature = Constant {
            id: f.id.clone(),
            params: f.params,
            ty: f.ty(),
        };
        self.check_signature(&signature)?;
        let vars: Vec<_> = f.args.iter().rev().cloned().collect();
        let result = self
            .infer(f.params, &vars, &f.body)
            .map_err(|e| format!("{}: {e}", f.id))?;
        if result != f.result {
            return Err(format!("{}: expected {:?}, got {result:?}", f.id, f.result));
        }
        self.constants.push(signature);
        Ok(())
    }
}
