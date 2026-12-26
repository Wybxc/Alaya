//! The specification is visible beside the proof. These bodies are symbolic
//! proof descriptions, with ordinary Rust functions available for automation.
use alaya::{logic, theorem};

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
