//! A trait dictionary selects ghost definitions. Alaya elaborates their
//! bodies and the common clause with the same catalog as a proof module.
pub use crate::Result;
use crate::{Catalog, Definition, Ty};
use serde::Serialize;
use std::marker::PhantomData;

/// The Rust type parameter records the trait's declared mathematical signature.
pub struct Ghost<F> {
    definition: Definition,
    signature: PhantomData<F>,
}

impl<F> Ghost<F> {
    pub fn new(definition: Definition) -> Self {
        Self {
            definition,
            signature: PhantomData,
        }
    }

    pub fn definition(self) -> Definition {
        self.definition
    }
}

/// Imported only inside the uncalled predicate emitted by contract attributes.
/// The result type gives rustc a common type for machine integers.
/// Lean interprets the projection and subsequent arithmetic over Int.
#[doc(hidden)]
pub trait IntegerModel: super::Model<Value = super::math::Int> {
    fn model(&self) -> i128;
}

impl<T: super::Model<Value = super::math::Int>> IntegerModel for T {
    fn model(&self) -> i128 {
        unreachable!("model projections are only available in specifications")
    }
}

/// Keep a qualified ghost function item and its typed arguments in the
/// uncalled contract helper. No implementation is executed to read a model.
#[doc(hidden)]
pub fn predicate<F, Args>(_member: fn() -> Ghost<F>, _args: Args) -> bool {
    unreachable!("ghost predicates are only available in specifications")
}

/// In a postcondition, identify the exact owner field selected by a
/// returned reference. The field is resolved by rustc, never by value.
#[doc(hidden)]
pub fn refers_to<T>(_: &T, _: T) -> bool {
    unreachable!("returned fields are only available in specifications")
}

/// Zero for a normal return, one when unwinding leaves the function.
#[doc(hidden)]
pub fn unwound() -> u8 {
    unreachable!("the exit tag is only available in postconditions")
}

/// Refer to the entry state from a postcondition.
#[doc(hidden)]
pub fn old<T>(_: T) -> T {
    unreachable!("entry values are only available in specifications")
}

/// Preserve a `#[logic]` function identity without running its factory.
#[doc(hidden)]
pub fn logic<Args>(_descriptor: crate::math::DefinitionFactory, _args: Args) -> bool {
    unreachable!("mathematical predicates are only available in specifications")
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Footprint {
    Value,
    FieldOf,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Method {
    footprint: Footprint,
    trait_id: &'static str,
    impl_id: &'static str,
    inputs: Vec<usize>,
    members: Vec<Definition>,
    ensures: Definition,
}

impl Method {
    /// Check the typed trait clause against the actual selected definitions.
    pub fn new(
        footprint: Footprint,
        trait_id: &'static str,
        impl_id: &'static str,
        inputs: Vec<usize>,
        members: Vec<Definition>,
        ensures: Definition,
    ) -> Result<Self> {
        let mut catalog = Catalog::standard();
        for member in &members {
            catalog.declare(member)?;
        }
        catalog.declare(&ensures)?;
        if ensures.result != Ty::Prop || ensures.args.len() != inputs.len() + 1 {
            return Err(
                "a method guarantee must be a proposition over its inputs and result".into(),
            );
        }
        Ok(Self {
            footprint,
            trait_id,
            impl_id,
            inputs,
            members,
            ensures,
        })
    }
}

/// Typed HIR constructors, used only inside the uncalled contract helper.
/// No call here can supply evidence of an entailment.
#[doc(hidden)]
pub mod spatial {
    pub fn emp() -> bool {
        unreachable!()
    }
    pub fn pure(_: bool) -> bool {
        unreachable!()
    }
    pub fn own<T>(_: T) -> bool {
        unreachable!()
    }
    pub fn points_to<T>(_: T, _: T) -> bool {
        unreachable!()
    }
    pub fn exists_at<T>(_: T, _: bool) -> bool {
        unreachable!()
    }
    pub fn sep(_: bool, _: bool) -> bool {
        unreachable!()
    }
    pub fn either(_: bool, _: bool) -> bool {
        unreachable!()
    }
}
