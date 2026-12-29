//! Congruence is determined by the endpoints and the supplied reasons.
//! Only the surface forms `.rewrite` and `by` may infer symmetry. The
//! evidence sent to Lean records every symmetry, reflexivity and application.
use super::{Frame, Head, Parser, error};
use crate::{Result, Term, Ty};
use syn::{Expr, ExprMethodCall, Token, punctuated::Punctuated};

pub(in crate::language::evidence) type Reasons = Punctuated<Expr, Token![,]>;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Lift,
    Rewrite,
    By,
}

impl Mode {
    pub fn name(self) -> &'static str {
        match self {
            Self::Lift => "Eq::lift",
            Self::Rewrite => ".rewrite",
            Self::By => "a `by` row",
        }
    }

    pub fn reversible(self) -> bool {
        self != Self::Lift
    }
}

struct Reason<'e> {
    source: &'e Expr,
    proposition: Term,
    reversible: bool,
}

impl<'a> Parser<'_, 'a> {
    pub(super) fn rewrite(
        &mut self,
        f: &Frame<'a>,
        method: &ExprMethodCall,
        expected: Option<&Term>,
        preferred: Option<String>,
    ) -> Result<String> {
        let goal =
            expected.ok_or_else(|| error(method, ".rewrite needs an expected proposition"))?;
        if method.args.is_empty() {
            return Err(error(method, ".rewrite needs at least one equality proof"));
        }
        let receiver = &method.receiver;
        let source = self.ctx.synthesize(f, receiver)?.ok_or_else(|| {
            error(
                receiver,
                "bind the receiver of .rewrite to a typed proof first",
            )
        })?;
        // Alaya transport takes an equality from the goal to the known
        // proposition. The method receiver supplies the second operand.
        let equality = Term::eq(Ty::Prop, goal.clone(), source.clone());
        let eq = self.lift_equalities(f, &method.args, Mode::Rewrite, &equality, None)?;
        let h = self.check(f, receiver, None, Some(&source))?;
        Ok(self.emit(f, preferred, Head::Transport, vec![eq, h]))
    }

    pub(super) fn lift_equalities(
        &mut self,
        f: &Frame<'a>,
        args: &Reasons,
        mode: Mode,
        expected: &Term,
        preferred: Option<String>,
    ) -> Result<String> {
        let (_, left, right) = expected.equation()?;
        let types = self.placements(f, args, mode, left, right)?;
        let reasons = args
            .iter()
            .zip(types)
            .map(|(source, proposition)| Reason {
                source,
                proposition,
                reversible: mode.reversible(),
            })
            .collect::<Vec<_>>();
        let mut rest = reasons.as_slice();
        let holes = self.holes.len();
        let result = self.lift_changes(f, &args[0], left, right, &mut rest, preferred)?;
        if let Some(extra) = rest.first() {
            return Err(error(
                extra.source,
                format!("unused equality proof in {}", mode.name()),
            ));
        }
        if mode.reversible() && self.holes.len() != holes {
            return Err(error(&args[0], "supply an explicit equality proof"));
        }
        Ok(result)
    }

    fn lift_changes(
        &mut self,
        f: &Frame<'a>,
        at: &Expr,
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
            if h.reversible
                && locals.agrees(depth, 0, x, right)?
                && locals.agrees(depth, 0, y, left)?
            {
                *rest = tail;
                let step = self.check(f, h.source, None, Some(&h.proposition))?;
                return Ok(self.emit(f, preferred, Head::Symm, vec![step]));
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
                None => error(at, "missing equality proof for a change"),
            });
        };
        let funcs = self.lift_changes(f, at, g, h, rest, None)?;
        let args = self.lift_changes(f, at, x, y, rest, None)?;
        Ok(self.emit(f, preferred, Head::Congr, vec![funcs, args]))
    }
}
