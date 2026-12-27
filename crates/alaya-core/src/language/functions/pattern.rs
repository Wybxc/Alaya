//! A tuple of pure proofs is a conjunction. Name each selected
//! projection with an ordinary checked cut. The parent is the sole
//! allowed input to these cuts. Later steps can restrict the leaves
//! independently, without authorizing a sibling.
use crate::language::{
    Code, Hint, Site,
    calls::Context,
    logic::{error, plain, site},
};
use crate::{Result, Term};
use syn::Pat;

pub(crate) struct Pattern {
    name: String,
    projections: Vec<(Site, String, Term, Hint)>,
}

impl Pattern {
    pub(crate) fn bind(ctx: &mut Context<'_>, pat: &Pat, p: &Term) -> Result<Self> {
        if matches!(pat, Pat::Tuple(_)) {
            let (line, col) = site(pat);
            let mut pattern = Self {
                name: format!("§pair_{line}_{col}"),
                projections: vec![],
            };
            pattern.collect(ctx, pat, p, &mut vec![])?;
            Ok(pattern)
        } else {
            let name = plain(pat)?;
            ctx.note(&name, p.clone())?;
            Ok(Self {
                name,
                projections: vec![],
            })
        }
    }

    fn collect(
        &mut self,
        ctx: &mut Context<'_>,
        pat: &Pat,
        p: &Term,
        path: &mut Vec<bool>,
    ) -> Result<()> {
        // A wildcard inside a pure conjunction introduces no name
        // or extra projection. The binding still checks its whole RHS.
        if matches!(pat, Pat::Wild(_)) {
            return crate::language::logic::unannotated_pat(pat);
        }
        if let Pat::Tuple(t) = pat {
            let (_, left, right) = p.binary_args("And").map_err(|_| {
                error(
                    pat,
                    "expected an existential package or a conjunction of pure facts",
                )
            })?;
            if t.elems.len() != 2 {
                return Err(error(t, "a conjunction binds two proofs"));
            }
            for (i, part) in [left, right].into_iter().enumerate() {
                path.push(i == 1);
                self.collect(ctx, &t.elems[i], part, path)?;
                path.pop();
            }
        } else {
            let name = plain(pat)?;
            ctx.note(&name, p.clone())?;
            self.projections.push((
                site(pat),
                name,
                p.clone(),
                Hint::projection(&self.name, path),
            ));
        }
        Ok(())
    }

    pub(crate) fn wrap(self, next: Code) -> (String, Code) {
        let code = self
            .projections
            .into_iter()
            .rev()
            .fold(next, |tail, (at, label, target, h)| {
                Code::Establish(at, label, target, h, Box::new(tail))
            });
        (self.name, code)
    }
}
