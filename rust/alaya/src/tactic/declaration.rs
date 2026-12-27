//! A shared elaboration path for surface declarations and library clients.
use super::*;
use crate::{Definition, Theorem};

pub struct Declaration {
    name: String,
    frame: Frame,
}

impl Declaration {
    pub fn new(name: impl Into<String>, params: usize) -> Self {
        Self {
            name: name.into(),
            frame: Frame {
                params,
                scopes: vec![ROOT],
                vars: vec![],
                facts: vec![],
                goal: Term::symbol("True"),
                pending: vec![],
                closed: None,
                branches: vec![],
                notes: vec![],
            },
        }
    }

    pub fn bind(&mut self, name: &str, ty: Ty) -> Local {
        let id = Local(fresh());
        self.frame.vars.insert(
            0,
            Variable {
                id,
                name: name.into(),
                ty,
            },
        );
        id
    }

    #[track_caller]
    pub fn define(self, db: &Catalog, result: Ty, body: impl Into<Expr>) -> Result<Definition> {
        let loc = std::panic::Location::caller();
        let check = |r: Result<()>| r.map_err(|e| format!("{loc} in {}: {e}", self.name));
        check(db.check_type(self.frame.params, &result))?;
        let mut args = vec![];
        for v in self.frame.vars.iter().rev() {
            db.check_type(self.frame.params, &v.ty)
                .map_err(|e| format!("{loc} in {}, argument {}: {e}", self.name, v.name))?;
            args.push(v.ty.clone());
        }
        let body = self
            .frame
            .lower(db, body.into(), Some(&result))
            .map_err(|e| format!("{loc} in {}: {e}", self.name))?;
        Ok(Definition::new(
            self.name,
            self.frame.params,
            args,
            result,
            body,
        ))
    }

    #[track_caller]
    pub fn theorem(self, db: &Catalog, body: impl Into<Expr>) -> Result<Theorem> {
        let d = self.define(db, Ty::Prop, body)?;
        let statement = d
            .args
            .into_iter()
            .rev()
            .fold(d.body, |body, a| Term::all(a, body));
        Ok(Theorem {
            id: d.id,
            params: d.params,
            statement,
        })
    }
}
