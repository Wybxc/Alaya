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
    /// Constructor fields and a package witness have already been bound.
    /// The remaining fields eliminate just one (possibly conjunctive) fact.
    pub(crate) fn bind(ctx: &mut Context<'_>, fields: &[&Pat], p: &Term) -> Result<Self> {
        let (&pat, rest) = fields.split_first().ok_or("missing evidence pattern")?;
        if !rest.is_empty() || matches!(pat, Pat::Tuple(_)) {
            let (line, col) = site(pat);
            let mut pattern = Self {
                name: format!("§pair_{line}_{col}"),
                projections: vec![],
            };
            pattern.collect_fields(ctx, fields, p, &mut vec![])?;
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

    /// (a, b, c) follows precisely the right spine of a ∧ (b ∧ c).
    /// Never reassociate a premise or give access to an unnamed sibling.
    fn collect_fields(
        &mut self,
        ctx: &mut Context<'_>,
        fields: &[&Pat],
        mut p: &Term,
        path: &mut Vec<bool>,
    ) -> Result<()> {
        let (last, prefix) = fields.split_last().ok_or("missing evidence pattern")?;
        let depth = path.len();
        for &field in prefix {
            let (_, left, right) = p.binary_args("And").map_err(|_| {
                error(
                    field,
                    "expected a conjunction for the remaining proof fields",
                )
            })?;
            path.push(false);
            self.collect(ctx, field, left, path)?;
            path.pop();
            path.push(true);
            p = right;
        }
        self.collect(ctx, last, p, path)?;
        path.truncate(depth);
        Ok(())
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
            if t.elems.len() < 2 {
                return Err(error(t, "a conjunction binds at least two proofs"));
            }
            self.collect_fields(ctx, &t.elems.iter().collect::<Vec<_>>(), p, path)?;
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
