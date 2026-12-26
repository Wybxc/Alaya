//! A binding uses the type of its right hand side. Only a pair
//! pattern eliminates an existential, even if it came from a call.
use crate::{
    Code, Hint, Site,
    calls::Context,
    logic::{error, plain, site, unannotated_pat},
    statements::selected,
};
use alaya::Result;
use syn::{Local, Pat, Stmt};

impl Context<'_> {
    pub(super) fn binding(
        &self,
        l: &Local,
        tail: &[Stmt],
        end: Site,
        default: &Hint,
    ) -> Result<Code> {
        unannotated_pat(&l.pat)?;
        let init = l
            .init
            .as_ref()
            .ok_or_else(|| error(l, "a binding needs a result"))?;
        if init.diverge.is_some() {
            return Err(error(l, "let-else needs coverage"));
        }
        let rhs = init.expr.as_ref();
        let loc = site(l);
        let mut child = self.clone();
        let (pattern, evidence, value) = match &l.pat {
            Pat::Type(t) => match self.scope.evidence_type(&t.ty)? {
                Some(p) => (t.pat.as_ref(), Some(p.proposition()), None),
                None => (t.pat.as_ref(), None, Some(self.scope.ty(&t.ty)?)),
            },
            pat => (pat, self.proof_type(rhs)?, None),
        };
        if let Some(p) = evidence {
            let mut hint = selected(self, &l.attrs, default)?;
            if !hint.2.is_empty() {
                return Err(error(l, "a binding supplies its own evidence"));
            }
            let recursive = self.induction_step(rhs, &p, &mut hint)?;
            if recursive.is_none() {
                hint.add_at(self, rhs, Some(&p))?;
            }
            if let Pat::Tuple(t) = pattern {
                if t.elems.len() != 2 {
                    return Err(error(t, "expected a witness and its evidence"));
                }
                let name = plain(&t.elems[0])?;
                let fact = plain(&t.elems[1])?;
                let (ty, post) = p
                    .bind("Exists")
                    .map_err(|_| error(t, "expected an existential package"))?;
                child.push_value(name, ty.clone())?;
                child.note(&fact, post.clone())?;
                let next = child.stmts(tail, end, default)?;
                return Ok(match recursive {
                    Some((inv, true)) => Code::Invoke(loc, fact, inv, hint, Box::new(next)),
                    Some((_, false)) => {
                        return Err(error(t, "bind a recursive proof before unpacking it"));
                    }
                    None => Code::Unpack(loc, fact, p, hint, Box::new(next)),
                });
            }
            let name = plain(pattern)?;
            child.note(&name, p.clone())?;
            let next = child.stmts(tail, end, default)?;
            return Ok(match recursive {
                Some((inv, false)) => Code::Invoke(loc, name, inv, hint, Box::new(next)),
                Some((_, true)) => {
                    return Err(error(
                        l,
                        "a recursive package currently needs a pair pattern",
                    ));
                }
                None => Code::Establish(loc, name, p, hint, Box::new(next)),
            });
        }
        if !l.attrs.is_empty() {
            return Err(error(l, "solver annotations require an evidence binding"));
        }
        if matches!(pattern, Pat::Tuple(_)) {
            return Err(error(pattern, "expected an existential package"));
        }
        let (ty, term) = self.scope.value(rhs, value.as_ref())?;
        child.push_value(plain(pattern)?, ty)?;
        let next = child.stmts(tail, end, default)?;
        Ok(Code::Let(loc, term, Box::new(next)))
    }
}
