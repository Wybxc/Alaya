//! Recover reflexivity and application congruence from a fixed equality.
//! Each changed subtree consumes the next supplied, oriented equality.
//! Neither the order of reasons nor the proof of a leaf can be inferred.
use super::{Frame, Head, Parser, error};
use alaya::{Result, Term};
use syn::{Expr, ExprCall};

struct Reason<'e> {
    source: &'e Expr,
    proposition: Term,
}

impl<'a> Parser<'_, 'a> {
    pub(super) fn lift_equalities(
        &mut self,
        f: &Frame<'a>,
        call: &ExprCall,
        expected: Option<&Term>,
        preferred: Option<String>,
    ) -> Result<String> {
        let Some((_, left, right)) = expected.and_then(|p| p.equation().ok()) else {
            return Err(error(call, "Eq::lift needs an expected equality"));
        };
        if call.args.is_empty() {
            return Err(error(call, "Eq::lift needs at least one equality proof"));
        }
        let types = self.placements(f, call, left, right)?;
        let reasons = call
            .args
            .iter()
            .zip(types)
            .map(|(source, proposition)| Reason {
                source,
                proposition,
            })
            .collect::<Vec<_>>();
        let mut rest = reasons.as_slice();
        let result = self.lift_changes(f, call, left, right, &mut rest, preferred)?;
        if let Some(extra) = rest.first() {
            return Err(error(extra.source, "unused equality proof in Eq::lift"));
        }
        Ok(result)
    }

    fn lift_changes(
        &mut self,
        f: &Frame<'a>,
        call: &ExprCall,
        left: &Term,
        right: &Term,
        rest: &mut &[Reason<'_>],
        preferred: Option<String>,
    ) -> Result<String> {
        let depth = f.values.vars.len();
        let locals = &self.ctx.facts;
        if locals.agrees(depth, 0, left, right)? {
            return Ok(self.emit(f, preferred, Head::Refl(left.clone()), vec![]));
        }
        if let Some((h, tail)) = rest.split_first() {
            let (_, x, y) = h.proposition.equation()?;
            if locals.agrees(depth, 0, x, left)? && locals.agrees(depth, 0, y, right)? {
                *rest = tail;
                return self.check(f, h.source, preferred, Some(&h.proposition));
            }
        }
        let l = locals.head(depth, left)?;
        let r = locals.head(depth, right)?;
        let (Term::App(g, x), Term::App(h, y)) = (l.as_ref(), r.as_ref()) else {
            return Err(match rest.first() {
                Some(arg) => error(
                    arg.source,
                    "equality does not explain the next change in this direction",
                ),
                None => error(call, "missing equality proof for a change in Eq::lift"),
            });
        };
        let funcs = self.lift_changes(f, call, g, h, rest, None)?;
        let args = self.lift_changes(f, call, x, y, rest, None)?;
        Ok(self.emit(f, preferred, Head::Congr, vec![funcs, args]))
    }
}
