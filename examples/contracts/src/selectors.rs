//! One pair selector contract with two implementations, and a separate
//! by-value contract on the same Larger type. The implementation of
//! `larger_mut` can independently be selected by the borrow crate's features.
use alaya::spec::math::{Int, Prop};

use borrowing::{first, larger_mut as select_larger};
use limits::maximum;

type Pair = (i32, i32);

#[alaya::model]
pub trait Select {
    #[ghost]
    fn accepts(x: Int, y: Int, chosen: Int) -> Prop;

    #[ensures(field_of(result, p))]
    #[ensures(Self::accepts(p.entry.0, p.entry.1, result.entry))]
    fn select(p: &mut Pair) -> &mut i32;
}

pub struct First;
pub struct Larger;

#[alaya::model]
impl Select for First {
    #[ghost]
    fn accepts(x: Int, y: Int, chosen: Int) -> Prop {
        chosen == x
    }

    fn select(p: &mut (i32, i32)) -> &mut i32 {
        first(p)
    }
}

#[alaya::model]
impl Select for Larger {
    #[ghost]
    fn accepts(x: Int, y: Int, chosen: Int) -> Prop {
        x <= chosen && y <= chosen
    }

    fn select(p: &mut (i32, i32)) -> &mut i32 {
        select_larger(p)
    }
}

/// A separate trait on the same Rust type. Its member has a different
/// signature and is applied once for each operand of the by-value call.
#[alaya::model]
pub trait Combine {
    #[ghost]
    fn accepts(input: Int, chosen: Int) -> Prop;

    #[ensures(Self::accepts(a, result) && Self::accepts(b, result))]
    fn combine(a: i32, b: i32) -> i32;
}

#[alaya::model]
impl Combine for Larger {
    #[ghost]
    fn accepts(input: Int, chosen: Int) -> Prop {
        input <= chosen
    }

    fn combine(a: i32, b: i32) -> i32 {
        maximum(a, b)
    }
}
