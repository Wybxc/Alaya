//! A shared elaboration path for surface declarations and library clients.
use crate::{Catalog, Definition, Expr, Local, Result, Term, Theorem, Ty};

struct Variable {
    id: Local,
    name: String,
    ty: Ty,
}

pub struct Declaration {
    name: String,
    params: usize,
    vars: Vec<Variable>,
}

impl Declaration {
    pub fn new(name: impl Into<String>, params: usize) -> Self {
        Self {
            name: name.into(),
            params,
            vars: Vec::new(),
        }
    }

    pub fn bind(&mut self, name: &str, ty: Ty) -> Local {
        let id = Local::fresh();
        self.vars.push(Variable {
            id,
            name: name.into(),
            ty,
        });
        id
    }

    #[track_caller]
    pub fn define(self, db: &Catalog, result: Ty, body: impl Into<Expr>) -> Result<Definition> {
        let loc = std::panic::Location::caller();
        let check = |r: Result<()>| r.map_err(|e| format!("{loc} in {}: {e}", self.name));
        check(db.check_type(self.params, &result))?;
        let mut args = vec![];
        for v in &self.vars {
            db.check_type(self.params, &v.ty)
                .map_err(|e| format!("{loc} in {}, argument {}: {e}", self.name, v.name))?;
            args.push(v.ty.clone());
        }
        let body = body
            .into()
            .lower(
                db,
                self.params,
                self.vars.into_iter().map(|v| (v.id, v.ty)),
                Some(&result),
            )
            .map_err(|e| format!("{loc} in {}: {e}", self.name))?;
        Ok(Definition::new(self.name, self.params, args, result, body))
    }

    #[track_caller]
    pub fn theorem(self, db: &Catalog, body: impl Into<Expr>) -> Result<Theorem> {
        self.define(db, Ty::Prop, body)?.into_theorem()
    }
}

impl Definition {
    pub fn into_theorem(self) -> Result<Theorem> {
        if self.result != Ty::Prop {
            return Err(format!("{}: a goal must return Prop", self.id));
        }
        Ok(Theorem {
            id: self.id,
            params: self.params,
            statement: self
                .args
                .into_iter()
                .rev()
                .fold(self.body, |p, t| Term::all(t, p)),
        })
    }
}
