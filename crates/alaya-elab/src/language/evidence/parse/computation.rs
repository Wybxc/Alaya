//! Computation is checked equality. Definitions lower to library recursors,
//! whose constructor equations have ordinary proof constants. Neither the
//! body of an abbreviation nor a reduction proposed here is trusted.
use super::{Frame, Head, Parser};
use crate::{BETA_FUEL, Result, Term};

impl<'a> Parser<'_, 'a> {
    pub(super) fn compute(&mut self, f: &Frame<'a>, source: &Term) -> Result<(Term, String)> {
        let value = source.normal()?;
        let mut head = &value;
        let mut args = vec![];
        while let Term::App(g, x) = head {
            args.push(x.as_ref());
            head = g;
        }
        args.reverse();
        let Term::Const(id, types) = head else {
            return Err("expected a structural definition".into());
        };
        let ([a, _], [base, step, xs, rest @ ..]) = (types.as_slice(), args.as_slice()) else {
            return Err("expected a fully applied structural definition".into());
        };
        if id != "List.recurse" {
            return Err("expected a structural definition".into());
        }
        let subject = self.ctx.facts.head(f.values.vars.len(), xs)?;
        let mut parameters = vec![(*base).clone(), (*step).clone()];
        let (rule, mut result) = if *subject == Term::nil(a.clone()) {
            ("List.recurse_nil", (*base).clone())
        } else if let Ok(([element], item, tail)) = subject.binary_args("List.cons")
            && element == a
        {
            let rec = head.clone().apps(parameters.clone()).app(tail.clone());
            parameters.extend([item.clone(), tail.clone()]);
            (
                "List.recurse_cons",
                (*step).clone().apps([item.clone(), tail.clone(), rec]),
            )
        } else {
            return Err("match the argument of the definition before unfolding it".into());
        };
        let theorem = self.emit(f, None, Head::Rule(rule.to_owned(), types.clone()), vec![]);
        let mut node = self.emit(f, None, Head::Specialize(parameters), vec![theorem]);
        for x in rest {
            let arg = self.emit(f, None, Head::Refl((*x).clone()), vec![]);
            node = self.emit(f, None, Head::Congr, vec![node, arg]);
            result = result.app((*x).clone());
        }
        Ok((
            result.normal()?,
            self.emit(f, None, Head::Normalize(BETA_FUEL), vec![node]),
        ))
    }

    /// Lift an explicit equality over applications. Under a binder a
    /// separate extensionality proof would be needed. Never capture a name.
    pub(super) fn substitute(
        &mut self,
        f: &Frame<'a>,
        t: &Term,
        x: &Term,
        y: &Term,
        reason: &str,
    ) -> Result<Option<(Term, String)>> {
        if self.ctx.facts.agrees(f.values.vars.len(), 0, t, x)? {
            return Ok(Some((y.clone(), reason.into())));
        }
        let Term::App(g, u) = t else { return Ok(None) };
        let left = self.substitute(f, g, x, y, reason)?;
        let right = self.substitute(f, u, x, y, reason)?;
        if left.is_none() && right.is_none() {
            return Ok(None);
        }
        let mut refl = |v: &Term| (v.clone(), self.emit(f, None, Head::Refl(v.clone()), vec![]));
        let (h, func) = left.unwrap_or_else(|| refl(g));
        let (v, arg) = right.unwrap_or_else(|| refl(u));
        let target = h.app(v);
        let proof = self.emit(f, None, Head::Congr, vec![func, arg]);
        Ok(Some((target, proof)))
    }
}
