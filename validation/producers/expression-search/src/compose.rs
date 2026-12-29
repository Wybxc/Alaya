//! Candidate execution evidence for a let-bound arithmetic expression.
use crate::{arithmetic, depth, eval, natural, reify, tree};
use alaya::Term;
use expressions::simplifier::{Expr, simplify};
use serde_json::{Value, json};
use std::{collections::BTreeSet, error::Error};
use substitution::substitute;

fn used(t: &Term, out: &mut BTreeSet<usize>) {
    if let Term::App(f, x) = t {
        if **f == Term::Var(1) {
            if let Some(n) = natural(x).and_then(|i| usize::try_from(i).ok()) {
                out.insert(n);
            }
        } else {
            used(f, out);
            used(x, out);
        }
    }
}

fn cost(t: &Expr, slot: usize, clone: usize) -> usize {
    match t {
        Expr::Var(i) if *i == slot => 1 + clone,
        Expr::Const(_) | Expr::Var(_) => 1,
        Expr::Add(x, y) | Expr::Mul(x, y) => 1 + cost(x, slot, clone).max(cost(y, slot, clone)),
    }
}

pub fn produce(body: &Term, value: &Term, rhs: &Term) -> Result<Value, Box<dyn Error>> {
    let mut occupied = BTreeSet::new();
    used(body, &mut occupied);
    let slot = (0..=occupied.len())
        .find(|i| !occupied.contains(i))
        .ok_or("no free slot")?;
    let e = arithmetic(body, Some(slot)).ok_or("invalid body or captured index")?;
    let v = reify(value).ok_or("invalid initializer")?;
    let mid = substitute(e.clone(), slot, &v);
    let out = simplify(mid.clone());
    if eval(&out, &Term::Var(0)) != *rhs {
        return Err("composed calls did not close this goal".into());
    }
    Ok(json!([
        "svr/compose/1",
        [
            "svr.transform.substitute.correct/v1",
            "svr.runtime.simplify.correct/v1"
        ],
        tree(&e),
        slot,
        tree(&v),
        tree(&mid),
        tree(&out),
        cost(&e, slot, depth(&v)),
        depth(&mid)
    ]))
}
