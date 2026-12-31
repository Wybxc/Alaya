//! Relate Rust types and trait methods to logical values and predicates.
//! The descriptors are input to the independent checker.
pub mod contract;
mod instances;
pub use alaya_macros::{ensures, model, predicate, requires, using};
use serde::Serialize;
use std::marker::PhantomData;

/// Compiler-only result of the nested predicate function emitted by contract attributes.
/// The driver follows its enclosing function and the typed HIR operands.
#[doc(hidden)]
pub struct Clauses<const PRE: usize, const POST: usize> {
    pub requires: [bool; PRE],
    pub ensures: [bool; POST],
}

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
        left: &'static Shape,
        right: &'static Shape,
    },
    Loan {
        value: &'static Shape,
    },
    /// A sort interpreted by the verification project's own catalog.
    #[serde(untagged)]
    Named(&'static str),
}

pub mod math {
    use super::Shape;
    use std::marker::PhantomData;

    pub trait Sort {
        /// A fixed sort for this type, available to rustc without executing user code.
        const SHAPE: Shape;
    }

    // Ghost sorts have no public values or executable projections.
    pub enum Int {}
    pub enum Prop {}
    pub enum Nat {}
    pub struct Loan<T>(PhantomData<T>);

    impl Sort for Int {
        const SHAPE: Shape = Shape::Int;
    }
    impl Sort for Nat {
        const SHAPE: Shape = Shape::Nat;
    }
    impl<A: Sort, B: Sort> Sort for (A, B) {
        const SHAPE: Shape = Shape::Pair {
            left: &A::SHAPE,
            right: &B::SHAPE,
        };
    }
    impl<T: Sort> Sort for Loan<T> {
        const SHAPE: Shape = Shape::Loan { value: &T::SHAPE };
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
    Integer,
    Natural,
    /// A struct with exactly one field. Its model is that field's model.
    Newtype,
    Deref,
    Product,
    Loan,
    Cases {
        rows: &'static [Case],
    },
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

pub const fn value<T: Model>() -> Declaration<T> {
    use math::Sort;
    Declaration {
        source: PhantomData,
        model: T::Value::SHAPE,
        projection: T::VIEW,
        ownership: Ownership::Value,
    }
}

pub const fn owned<T: Ownable>() -> Declaration<T> {
    Declaration {
        ownership: T::OWN,
        ..value::<T>()
    }
}
