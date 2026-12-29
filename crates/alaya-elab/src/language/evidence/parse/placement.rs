//! Determine where an ordered list of supplied reasons can act. The only
//! choices concern positions in the given terms. Neither proof terms nor
//! available rules are enumerated.
use super::{
    Frame, Parser,
    congruence::{Mode, Reasons},
    error,
};
use crate::{Result, Term};
use std::collections::BTreeMap;
use syn::Expr;

struct Input<'e> {
    source: &'e Expr,
    // A complete type is rigid. An incomplete application may need an
    // expected equality. Blocks and proof holes can be checked only.
    inferred: Result<Option<Term>>,
}

#[derive(Clone)]
enum Ways {
    One(Vec<Term>),
    Many,
}

// The key is the number of consumed source operands. A suffix depends
// only on this index, so two ways of reaching it can never become unique.
type Prefixes = BTreeMap<usize, Ways>;

fn record(prefixes: &mut Prefixes, index: usize, ways: Ways) {
    prefixes
        .entry(index)
        .and_modify(|w| *w = Ways::Many)
        .or_insert(ways);
}

impl Ways {
    fn push(&self, p: Term) -> Self {
        match self {
            Self::One(previous) => {
                let mut next = previous.clone();
                next.push(p);
                Self::One(next)
            }
            Self::Many => Self::Many,
        }
    }
}

impl Parser<'_, '_> {
    pub(super) fn placements(
        &self,
        f: &Frame<'_>,
        args: &Reasons,
        mode: Mode,
        left: &Term,
        right: &Term,
    ) -> Result<Vec<Term>> {
        let mut inputs = Vec::with_capacity(args.len());
        for source in args {
            let inferred = match source {
                Expr::Path(p) if p.qself.is_none() => {
                    let Some((_, q)) = self.ctx.reference(f, &p.path, None, true)? else {
                        return Err(error(
                            p,
                            format!("scope: unknown local evidence {}", super::path(&p.path)?),
                        ));
                    };
                    Ok(Some(q))
                }
                _ => self.ctx.synthesize(f, source),
            };
            if let Ok(Some(p)) = &inferred
                && p.equation().is_err()
            {
                return Err(error(source, "expected an equality proof"));
            }
            if mode.reversible() && matches!(inferred, Ok(None)) {
                return Err(error(
                    source,
                    format!(
                        "{} needs a supplied equality proof. Bind it to a typed name first",
                        mode.name()
                    ),
                ));
            }
            inputs.push(Input { source, inferred });
        }
        // Preserve the original fully typed path and its local diagnostics.
        let Some(pending) = inputs
            .iter()
            .find(|arg| !matches!(arg.inferred, Ok(Some(_))))
        else {
            return inputs
                .into_iter()
                .map(|arg| {
                    arg.inferred?
                        .ok_or_else(|| error(arg.source, "expected an equality proof"))
                })
                .collect();
        };
        let start = Prefixes::from([(0, Ways::One(vec![]))]);
        let mut solutions = self.align_changes(f, &inputs, mode, left, right, start)?;
        match solutions.remove(&inputs.len()) {
            Some(Ways::One(placed)) => Ok(placed),
            Some(Ways::Many) => Err(error(
                pending.source,
                format!(
                    "ambiguous change in {}, give this equality a type or supply its mathematical arguments",
                    mode.name()
                ),
            )),
            None => Err(match &pending.inferred {
                Err(why) => error(
                    pending.source,
                    format!(
                        "no matching change in {}. Without a target, {why}",
                        mode.name()
                    ),
                ),
                _ => error(
                    pending.source,
                    format!(
                        "no ordered placement in {}, give this equality a type",
                        mode.name()
                    ),
                ),
            }),
        }
    }

    fn align_changes(
        &self,
        f: &Frame<'_>,
        inputs: &[Input<'_>],
        mode: Mode,
        left: &Term,
        right: &Term,
        mut before: Prefixes,
    ) -> Result<Prefixes> {
        let depth = f.values.vars.len();
        let locals = &self.ctx.facts;
        if before.is_empty() || locals.agrees(depth, 0, left, right)? {
            return Ok(before);
        }
        let mut after = Prefixes::new();
        let mut stop = vec![];
        for (&i, ways) in &before {
            let Some(arg) = inputs.get(i) else { continue };
            match &arg.inferred {
                Ok(Some(p)) => {
                    let (_, x, y) = p.equation()?;
                    let fits = |a, b| -> Result<bool> {
                        Ok(locals.agrees(depth, 0, x, a)? && locals.agrees(depth, 0, y, b)?)
                    };
                    if fits(left, right)? || (mode.reversible() && fits(right, left)?) {
                        // A fully instantiated reason determines its own position.
                        stop.push(i);
                        record(&mut after, i + 1, ways.push(p.clone()));
                    }
                }
                unknown => {
                    let Some(t) = f.ty(left) else { continue };
                    if f.ty(right).as_ref() != Some(&t) {
                        continue;
                    }
                    // At most two endpoint constraints per position. An
                    // application that fits both must be disambiguated.
                    let orientations = [(left, right), (right, left)];
                    for (a, b) in orientations
                        .into_iter()
                        .take(1 + usize::from(mode.reversible()))
                    {
                        let at = Term::eq(t.clone(), a.clone(), b.clone());
                        if unknown.is_err() {
                            let Ok(Some(q)) = self.ctx.proposition_at(f, arg.source, Some(&at))
                            else {
                                continue;
                            };
                            if !locals.agrees(depth, 0, &q, &at)? {
                                continue;
                            }
                        }
                        record(&mut after, i + 1, ways.push(at));
                    }
                }
            }
        }
        for i in stop {
            before.remove(&i);
        }
        if !before.is_empty() {
            let l = locals.head(depth, left)?;
            let r = locals.head(depth, right)?;
            if let (Term::App(g, x), Term::App(h, y)) = (l.as_ref(), r.as_ref()) {
                let mid = self.align_changes(f, inputs, mode, g, h, before)?;
                for (i, ways) in self.align_changes(f, inputs, mode, x, y, mid)? {
                    record(&mut after, i, ways);
                }
            }
        }
        Ok(after)
    }
}
