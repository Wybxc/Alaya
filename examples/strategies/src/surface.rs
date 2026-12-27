//! Mathematical descriptors and one ordinary Rust strategy.
use alaya::{ProofResult, Tactic, goal, logic};

/// This is ordinary Rust control flow. The loop terminates because each
/// successful rewrite removes an addition and never introduces another.
pub fn strip_zeros(p: &mut Tactic) -> ProofResult<()> {
    while !p.candidates("Nat.add_zero")?.is_empty() {
        p.rewrite("Nat.add_zero")?;
    }
    p.refl()
}

#[logic]
pub fn even(n: Int) -> Prop {
    exists(|k: Int| n == 2 * k)
}

pub mod naturals {
    use super::*;

    #[logic]
    pub fn even(n: Nat) -> Prop {
        exists(|k: Nat| n == 2 * k)
    }

    #[goal(definitions(even))]
    pub fn double_is_even(n: Nat) -> Prop {
        even(2 * n)
    }
}

#[logic]
pub fn mapped() -> List<Bool> {
    List::map::<Nat, Bool>(Nat::evenB, cons(0, cons(1, cons(2, List::nil))))
}

#[goal]
pub fn assoc_statement<A>(xs: List<A>, ys: List<A>, zs: List<A>) -> Prop {
    append(append(xs, ys), zs) == append(xs, append(ys, zs))
}

#[goal]
pub fn map_comp<A, B, C>(f: fn(A) -> B, g: fn(B) -> C, xs: List<A>) -> Prop {
    map(g, map(f, xs)) == map(|x: A| g(f(x)), xs)
}
