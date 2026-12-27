//! Relate Rust types and trait methods to logical values and predicates.
//! The descriptors are input to the independent checker.
pub mod contract;
mod instances;
pub use alaya_macros::{model, predicate, spec};
use serde::Serialize;
use std::marker::PhantomData;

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
    Pair {
        left: Box<Shape>,
        right: Box<Shape>,
    },
    Loan {
        value: Box<Shape>,
    },
    /// A sort interpreted by the verification project's own catalog.
    #[serde(untagged)]
    Named(&'static str),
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
#[serde(bound(serialize = ""))]
pub struct Declaration<T: Model> {
    #[serde(skip)]
    source: PhantomData<fn(T)>,
    model: Shape,
    projection: Projection,
    ownership: Ownership,
}

pub fn value<T: Model>() -> Declaration<T> {
    use math::Sort;
    Declaration {
        source: PhantomData,
        model: T::Value::shape(),
        projection: T::VIEW,
        ownership: Ownership::Value,
    }
}

pub fn owned<T: Ownable>() -> Declaration<T> {
    Declaration {
        ownership: T::OWN,
        ..value::<T>()
    }
}
