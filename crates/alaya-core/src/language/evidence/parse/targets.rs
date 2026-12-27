//! Expected judgments for ordinary blocks inside a selected inference.
//! A neighbour supplies only a proposition. Every operand is still
//! elaborated in place and checked by Alaya, even if its type was used.
use super::{Edge, Expr, Frame, Head, Parser};
use crate::{Direction, Term, Ty};

impl Frame<'_> {
    pub(super) fn ty(&self, e: &Term) -> Option<Ty> {
        let vars = self
            .values
            .vars
            .iter()
            .rev()
            .map(|x| x.1.clone())
            .collect::<Vec<_>>();
        self.values
            .profile
            .catalog
            .infer(self.values.params.len(), &vars, e)
            .ok()
    }

    fn equality(&self, x: &Term, y: &Term) -> Option<Term> {
        Some(Term::eq(self.ty(x)?, x.clone(), y.clone()))
    }
}

fn select<'a>(t: &'a Term, path: &[Edge]) -> Option<&'a Term> {
    path.iter().try_fold(t, |p, e| match (p, e) {
        (Term::App(f, _), Edge::Fn) => Some(f.as_ref()),
        (Term::App(_, x), Edge::Arg) => Some(x.as_ref()),
        _ => None,
    })
}

impl Parser<'_, '_> {
    pub(super) fn targets(
        &self,
        f: &Frame<'_>,
        op: &Head,
        children: &[&Expr],
        expected: Option<&Term>,
    ) -> [Option<Term>; 2] {
        let mut out = [None, None];
        if self.ctx.quoted {
            return out;
        }
        // A probe can lack an expected type. The actual recursive call
        // always checks the chosen expression and reports its errors.
        let known = |arg| self.ctx.synthesize(f, arg).ok().flatten();
        let eq = expected.and_then(|p| p.equation().ok());
        match (op, children) {
            (Head::Trans, [a, b]) => {
                if let Some((ty, x, z)) = eq {
                    if let Some(p) = known(b)
                        && let Ok((_, y, _)) = p.equation()
                    {
                        out[0] = Some(Term::eq(ty.clone(), x.clone(), y.clone()));
                    }
                    if let Some(p) = known(a)
                        && let Ok((_, _, y)) = p.equation()
                    {
                        out[1] = Some(Term::eq(ty.clone(), y.clone(), z.clone()));
                    }
                }
            }
            (Head::Symm, [_]) => {
                out[0] = eq.map(|(t, x, y)| Term::eq(t.clone(), y.clone(), x.clone()));
            }
            (Head::Congr, [_, _]) => {
                if let Some((_, Term::App(g, x), Term::App(h, y))) = eq {
                    out = [f.equality(g, h), f.equality(x, y)];
                }
            }
            (Head::Both, [_, _]) => {
                if let Some((_, p, q)) = expected.and_then(|p| p.binary_args("And").ok()) {
                    out = [Some(p.clone()), Some(q.clone())];
                }
            }
            (Head::Unfold(id, goal), [_]) => {
                if let Some(d) = f.values.profile.definitions.iter().find(|d| d.id == *id) {
                    out[0] = d.unfold(goal).and_then(|t| t.normal()).ok();
                }
            }
            (Head::ModusPonens, [a, b]) => {
                if let (Some(q), Some(p)) = (expected, known(b)) {
                    out[0] = Some(Term::imp(p, q.clone()));
                }
                if let Some(p) = known(a)
                    && let Ok((_, h, _)) = p.binary_args("Imp")
                {
                    out[1] = Some(h.clone());
                }
            }
            (Head::Transport, [a, b]) => {
                if let (Some(p), Some(q)) = (expected, known(b)) {
                    out[0] = Some(Term::eq(Ty::Prop, p.clone(), q));
                }
                if let Some(p) = known(a)
                    && let Ok((Ty::Prop, _, q)) = p.equation()
                {
                    out[1] = Some(q.clone());
                }
            }
            (Head::Witness(p, x), [_]) => {
                out[0] = p.bind("Exists").and_then(|(_, body)| body.open(x)).ok();
            }
            (Head::Eliminate(result), [h, _]) => {
                if let Some(p) = known(h)
                    && let Ok((ty, post)) = p.bind("Exists")
                    && let Ok(q) = result.shift(1)
                {
                    out[1] = Some(Term::all(ty.clone(), Term::imp(post.clone(), q)));
                }
            }
            (Head::Rewrite(direction, path, x, y), [_]) => {
                if let (Some(a), Some(b)) = (select(x, path), select(y, path)) {
                    out[0] = match direction {
                        Direction::Forward => f.equality(a, b),
                        Direction::Backward => f.equality(b, a),
                    };
                }
            }
            _ => {}
        }
        out
    }
}
