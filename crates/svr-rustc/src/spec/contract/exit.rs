//! Reading a Rust return value requires a normal exit. A zero inserted
//! into an exceptional observation is padding, never a Rust value.
//! Preserve the source short-circuiting of && and ||. Negation must not
//! turn a read of a missing result into a true postcondition.
use super::{Clause, Formula, Logical, Scalar, bin, both};
use std::ops::Range;

fn reads(x: &Scalar, result: &Range<usize>) -> bool {
    use Scalar::*;
    match x {
        Int(_) => false,
        Slot(i) => result.contains(i),
        Add(a, b)
        | Sub(a, b)
        | Mul(a, b)
        | Eq(a, b)
        | Ne(a, b)
        | Lt(a, b)
        | Le(a, b)
        | And(a, b)
        | Or(a, b) => reads(a, result) || reads(b, result),
    }
}

fn spatial(x: &Formula<Scalar>, result: &Range<usize>) -> bool {
    use Formula::*;
    match x {
        Emp => false,
        Pure(t) | Own(t) => reads(t, result),
        PointsTo(a, b) => reads(a, result) || reads(b, result),
        ExistsAt(p, body) => reads(p, result) || spatial(body, result),
        Sep(a, b) | Either(a, b) => spatial(a, result) || spatial(b, result),
    }
}

pub(super) fn combine(a: Option<Clause>, b: Option<Clause>) -> Option<Clause> {
    match (a, b) {
        (Some(x), Some(y)) => Some(both(x, y)),
        (x, y) => x.or(y),
    }
}

fn required(x: &Clause, tag: usize, result: &Range<usize>) -> Option<Clause> {
    use Logical::*;
    let normal = || Clause::Scalar(bin(Scalar::Eq, Scalar::Slot(tag), Scalar::Int("0".into())));
    match x {
        Clause::Scalar(s) => reads(s, result).then(normal),
        Clause::Logical(Spatial(f)) => spatial(f, result).then(normal),
        Clause::Logical(Predicate(_, args)) => args.iter().any(|s| reads(s, result)).then(normal),
        Clause::Logical(Not(a)) => required(a, tag, result),
        Clause::Logical(Iff(a, b)) => combine(required(a, tag, result), required(b, tag, result)),
        Clause::Logical(op @ (And(a, b) | Or(a, b))) => {
            let right = required(b, tag, result).map(|r| {
                let skip = if matches!(op, And(..)) {
                    Clause::Logical(Not(a.clone()))
                } else {
                    *a.clone()
                };
                Clause::Logical(bin(Or, skip, r))
            });
            combine(required(a, tag, result), right)
        }
    }
}

/// Keep the assertions themselves intact. This also leaves the ownership
/// boundaries of a fixed spatial formula visible to the verifier.
pub(super) fn check(ensures: &mut Vec<Clause>, tag: usize, width: usize) {
    // Final observations of borrowed arguments immediately follow this
    // half-open interval and remain valid on either exit.
    let result = tag + 1..tag + 1 + width;
    let conditions = ensures
        .iter()
        .filter_map(|x| required(x, tag, &result))
        .collect::<Vec<_>>();
    ensures.extend(conditions);
}
