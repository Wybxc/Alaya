//! The specification is visible beside the proof. These bodies are symbolic
//! proof descriptions, with ordinary Rust functions available for automation.
use alaya::{ProofResult, Tactic, logic, theorem};

/// This is ordinary Rust control flow. The loop terminates because each
/// successful rewrite removes an addition and never introduces another.
pub fn strip_zeros(p: &mut Tactic) -> ProofResult<()> {
    while !p.candidates("Nat.add_zero")?.is_empty() {
        p.rewrite("Nat.add_zero")?;
    }
    p.refl()
}

/// The theorem is symbolic. Only the explicit tactic runs as an algorithm.
#[theorem]
#[ensures(((x + 0) + (y + 0)) + 0 == x + y)]
pub fn nested_additions(x: Nat, y: Nat) {
    show! { ((x + 0) + (y + 0)) + 0 == x + y by tactic(strip_zeros) }
}

#[logic]
pub fn even(n: Int) -> Prop {
    exists(|k: Int| n == 2 * k)
}

#[theorem]
#[ensures(even(2 * n))]
pub fn double_is_even(n: Int) {
    witness(n);
}

pub mod naturals {
    use super::*;

    #[logic]
    pub fn even(n: Nat) -> Prop {
        exists(|k: Nat| n == 2 * k)
    }

    #[theorem]
    pub fn double_is_even(n: Nat) -> Prop {
        self::even(2 * n)
    }
}

#[logic]
pub fn mapped() -> List<Bool> {
    List::map::<Nat, Bool>(Nat::evenB, cons(0, cons(1, cons(2, Nil))))
}

#[theorem]
pub fn assoc_statement<A>(xs: List<A>, ys: List<A>, zs: List<A>) -> Prop {
    append(append(xs, ys), zs) == append(xs, append(ys, zs))
}

#[theorem]
#[ensures((xs ++ ys) ++ zs == xs ++ (ys ++ zs))]
pub fn append_assoc<A>(xs: List<A>, ys: List<A>, zs: List<A>) {
    match xs {
        Nil => {}
        Cons(_, tail) => append_assoc(tail, ys, zs),
    }
}

#[theorem]
#[ensures((xs ++ ys) ++ zs == xs ++ (ys ++ zs))]
pub fn append_declarative<A>(xs: List<A>, ys: List<A>, zs: List<A>) {
    match xs {
        Nil => {}
        Cons(x, tail) => {
            have! {
                ih: (tail ++ ys) ++ zs == tail ++ (ys ++ zs)
                by append_declarative(tail, ys, zs)
            }
            show! {
                ((x :: tail) ++ ys) ++ zs == (x :: tail) ++ (ys ++ zs)
                using [List::cons_append, ih]
            }
        }
    }
}

#[theorem]
#[ensures((xs ++ ys) ++ zs == xs ++ (ys ++ zs))]
pub fn append_calculation<A>(xs: List<A>, ys: List<A>, zs: List<A>) {
    match xs {
        Nil => {}
        Cons(x, tail) => {
            calc! {
                ((x :: tail) ++ ys) ++ zs
                == x :: ((tail ++ ys) ++ zs)
                == x :: (tail ++ (ys ++ zs)) by append_calculation(tail, ys, zs)
                == (x :: tail) ++ (ys ++ zs)
            }
        }
    }
}

#[theorem]
#[requires(a <= b)]
#[requires(b <= c)]
#[requires(c <= d)]
#[ensures(a <= d)]
pub fn le_chain(a: Int, b: Int, c: Int, d: Int) {
    Int::le_trans(a, b, c);
    Int::le_trans(a, c, d);
}

/// The logical result exports an existential, with no executable return value.
#[theorem]
#[ensures(result > n)]
pub fn larger(n: Int) -> Int {
    n + 1
}

#[theorem]
#[ensures(map(g, map(f, xs)) == map(|x: A| g(f(x)), xs))]
pub fn map_comp<A, B, C>(f: fn(A) -> B, g: fn(B) -> C, xs: List<A>) {
    match xs {
        Nil => {}
        Cons(_, tail) => map_comp(f, g, tail),
    }
}

#[theorem]
#[ensures(result >= a)]
#[ensures(result >= b)]
pub fn upper_bound(a: Int, b: Int) -> Int {
    if a >= b { a } else { b }
}
