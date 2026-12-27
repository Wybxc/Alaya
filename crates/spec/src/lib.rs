//! The associated type is resolved by Rust. The predicate is verification
//! input and cannot mint a proof, an owned value, or an executable projection.
#![forbid(unsafe_code)]

extern crate self as svr_spec;

pub mod contract;
mod instances;
pub mod selectors;

use serde::Serialize;
pub use svr_spec_macros::{model, predicate, spec};

/// The mathematical values visible in contracts, selected by Rust.
pub trait Model {
    type Value: math::Sort;
    const VIEW: Projection;
}

/// Additional resource semantics for a non-structural representation.
/// A view alone cannot authorize opening a box or writing a reference.
pub trait Ownable: Model {
    const OWN: Ownership;
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Shape {
    Int,
    Nat,
    Expr,
    Pair { left: Box<Shape>, right: Box<Shape> },
    Loan { value: Box<Shape> },
}

pub mod math {
    use super::Shape;
    use std::marker::PhantomData;

    pub trait Sort {
        fn shape() -> Shape;
    }

    // Ghost sorts have no public values or executable projections.
    pub enum Int {}
    pub enum Prop {}
    pub enum Nat {}
    pub enum Expr {}
    pub struct Loan<T>(PhantomData<T>);

    impl Sort for Int {
        fn shape() -> Shape {
            Shape::Int
        }
    }
    impl Sort for Nat {
        fn shape() -> Shape {
            Shape::Nat
        }
    }
    impl Sort for Expr {
        fn shape() -> Shape {
            Shape::Expr
        }
    }
    impl<A: Sort, B: Sort> Sort for (A, B) {
        fn shape() -> Shape {
            Shape::Pair {
                left: Box::new(A::shape()),
                right: Box::new(B::shape()),
            }
        }
    }
    impl<T: Sort> Sort for Loan<T> {
        fn shape() -> Shape {
            Shape::Loan {
                value: Box::new(T::shape()),
            }
        }
    }
}

/// Structural projections preserve field order and multiplicity.
#[derive(Debug, Serialize)]
pub struct Case {
    pub concrete: &'static str,
    pub logical: &'static str,
    pub fields: usize,
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Projection {
    Signed,
    Natural,
    Deref,
    Product,
    Loan,
    Cases { rows: &'static [Case] },
}

#[derive(Debug, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Ownership {
    Value,
    Boxed,
    Exclusive,
}

#[derive(Debug, Serialize)]
pub struct Declaration {
    model: Shape,
    projection: Projection,
    ownership: Ownership,
}

pub fn value<T: Model>() -> Declaration {
    use math::Sort;
    Declaration {
        model: T::Value::shape(),
        projection: T::VIEW,
        ownership: Ownership::Value,
    }
}

pub fn owned<T: Ownable>() -> Declaration {
    Declaration {
        ownership: T::OWN,
        ..value::<T>()
    }
}
