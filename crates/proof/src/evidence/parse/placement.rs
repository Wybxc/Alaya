//! Determine where an ordered list of supplied reasons can act. The only
//! choices concern positions in the given terms. Neither proof terms nor
//! available rules are enumerated.
use super::{Frame, Parser, error};
use alaya::{Result, Term};
use std::collections::BTreeMap;
use syn::{Expr, ExprCall};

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
        call: &ExprCall,
        left: &Term,
        right: &Term,
    ) -> Result<Vec<Term>> {
        let mut inputs = Vec::with_capacity(call.args.len());
        for source in &call.args {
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
        let mut solutions = self.align_changes(f, &inputs, left, right, start)?;
        match solutions.remove(&inputs.len()) {
            Some(Ways::One(placed)) => Ok(placed),
            Some(Ways::Many) => Err(error(
                call,
                "ambiguous change in Eq::lift, give this equality a type or supply its mathematical arguments",
            )),
            None => Err(match &pending.inferred {
                Err(why) => error(
                    call,
                    format!("no matching change in Eq::lift. Without a target, {why}"),
                ),
                _ => error(
                    pending.source,
                    "no ordered placement in Eq::lift, give this equality a type",
                ),
            }),
        }
    }

    fn align_changes(
        &self,
        f: &Frame<'_>,
        inputs: &[Input<'_>],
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
            let p = match &arg.inferred {
                Ok(Some(p)) => {
                    let (_, x, y) = p.equation()?;
                    if !locals.agrees(depth, 0, x, left)? || !locals.agrees(depth, 0, y, right)? {
                        continue;
                    }
                    // A supplied whole equality always stops descent here.
                    stop.push(i);
                    p.clone()
                }
                unknown => {
                    let Some(t) = f.ty(left) else { continue };
                    if f.ty(right).as_ref() != Some(&t) {
                        continue;
                    }
                    let at = Term::eq(t, left.clone(), right.clone());
                    if unknown.is_err() {
                        // The same application matcher must succeed with
                        // just this expected type. Errors are never evidence.
                        let Ok(Some(q)) = self.ctx.proposition_at(f, arg.source, Some(&at)) else {
                            continue;
                        };
                        if !locals.agrees(depth, 0, &q, &at)? {
                            continue;
                        }
                    }
                    at
                }
            };
            record(&mut after, i + 1, ways.push(p));
        }
        for i in stop {
            before.remove(&i);
        }
        if !before.is_empty() {
            let l = locals.head(depth, left)?;
            let r = locals.head(depth, right)?;
            if let (Term::App(g, x), Term::App(h, y)) = (l.as_ref(), r.as_ref()) {
                let mid = self.align_changes(f, inputs, g, h, before)?;
                for (i, ways) in self.align_changes(f, inputs, x, y, mid)? {
                    record(&mut after, i, ways);
                }
            }
        }
        Ok(after)
    }
}
