//! Candidate execution evidence for a let-bound arithmetic expression.
use crate::{arithmetic, depth, eval, natural, reify, tree};
use alaya::Term;
use serde_json::{Value, json};
use std::{collections::BTreeSet, error::Error};
use svr_runtime::simplifier::{Expr, simplify};
use svr_transform::substitute;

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slot_must_not_capture_a_free_index() {
        let free = Term::Var(1).app(Term::nat(0));
        let body = Term::binary("Int.add", Term::Var(0), free);
        assert!(arithmetic(&body, Some(0)).is_none());
        let rhs = Term::binary("Int.add", Term::int(7), Term::Var(0).app(Term::nat(0)));
        let r = produce(&body, &Term::int(7), &rhs).unwrap();
        assert_eq!(r[3], 1);
    }
}
