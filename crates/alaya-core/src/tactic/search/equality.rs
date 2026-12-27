//! Bounded bidirectional equality search. Store proposals in a forest. Only
//! the two paths to a common term are compiled to certificate nodes.
use super::*;
use crate::simplify::Change;
use std::collections::HashMap;

struct Visit {
    term: Term,
    right: bool,
    parent: Option<(usize, Change)>,
}

fn path(
    nodes: &mut [Visit],
    mut i: usize,
    ty: &Ty,
    b: &mut Builder,
    scope: ScopeId,
) -> Option<StepId> {
    let mut rev = vec![];
    while let Some((parent, change)) = nodes[i].parent.take() {
        rev.push((parent, change, i));
        i = parent;
    }
    let mut steps = rev.into_iter().rev().map(|(from, change, to)| {
        let source = &nodes[from].term;
        let (raw, h) = change.emit(b, scope, source);
        let result = &nodes[to].term;
        if raw == *result {
            h
        } else {
            let eq = Term::eq(ty.clone(), source.clone(), result.clone());
            b.step(scope, I::Convert(eq, h, BETA_FUEL))
        }
    });
    let first = steps.next()?;
    let rest: Vec<_> = steps.collect();
    Some(chain(b, scope, first, rest))
}

impl Tactic {
    pub(super) fn equality_search(
        &mut self,
        equations: &[(Schema, Direction)],
    ) -> ProofResult<bool> {
        let Ok((ty, l, r)) = self.frame.goal.equation() else {
            return Ok(false);
        };
        if l == r {
            self.refl()?;
            return Ok(true);
        }
        let mut sim = Simplifier::new(&self.db);
        for (schema, dir) in equations {
            self.check(sim.add_schema(schema.clone(), *dir))?;
            // Ground local equalities can be used in either direction without
            // introducing new unknowns (for example, a=b and a=c imply b=c).
            if schema.local.is_some() && schema.binders().0.is_empty() && *dir == Direction::Forward
            {
                self.check(sim.add_schema(schema.clone(), Direction::Backward))?;
            }
        }
        let mut nodes = vec![
            Visit {
                term: l.clone(),
                right: false,
                parent: None,
            },
            Visit {
                term: r.clone(),
                right: true,
                parent: None,
            },
        ];
        let mut seen = HashMap::from([(l.clone(), 0), (r.clone(), 1)]);
        let vars = self.frame.types();
        let mut i = 0;
        const MAX_NODES: usize = 512;
        while i < nodes.len() && nodes.len() < MAX_NODES {
            let right = nodes[i].right;
            let choices = self.check(sim.choices(self.frame.params, &vars, &nodes[i].term, 64))?;
            for ch in choices {
                let term = self.check(ch.output.normal())?;
                let id = nodes.len();
                if let Some(&j) = seen.get(&term) {
                    if nodes[j].right == right {
                        continue;
                    }
                    nodes.push(Visit {
                        term,
                        right,
                        parent: Some((i, ch)),
                    });
                    let (a, b) = if right { (j, id) } else { (id, j) };
                    let scope = self.frame.scope();
                    let left = path(&mut nodes, a, ty, &mut self.b, scope);
                    let right = path(&mut nodes, b, ty, &mut self.b, scope)
                        .map(|h| self.b.step(scope, I::Symm(h)));
                    let proof = match (left, right) {
                        (Some(h), Some(k)) => self.b.step(scope, I::Trans(h, k)),
                        (Some(h), None) | (None, Some(h)) => h,
                        (None, None) => unreachable!(),
                    };
                    self.close(proof);
                    return Ok(true);
                }
                seen.insert(term.clone(), id);
                nodes.push(Visit {
                    term,
                    right,
                    parent: Some((i, ch)),
                });
            }
            i += 1;
        }
        Ok(false)
    }
}
