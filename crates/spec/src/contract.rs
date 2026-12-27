//! A trait dictionary selects ghost definitions. Alaya elaborates their
//! bodies and the common clause with the same catalog as a proof module.
pub use alaya::Result;
use alaya::{Catalog, Definition, math::Profile};
use serde::Serialize;
use std::marker::PhantomData;

/// The Rust type parameter records the trait's declared mathematical signature.
pub struct Ghost<F> {
    id: &'static str,
    source: &'static str,
    signature: PhantomData<F>,
}

impl<F> Ghost<F> {
    pub fn new(id: &'static str, source: &'static str) -> Self {
        Self {
            id,
            source,
            signature: PhantomData,
        }
    }

    pub fn definition(&self) -> Result<Definition> {
        Profile::new(Catalog::standard()).definition(self.id, self.source)
    }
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
    target: &'static str,
    members: Vec<Definition>,
    ensures: Definition,
}

impl Method {
    /// Elaborate the trait clause after resolving the chosen implementation.
    pub fn new(
        footprint: Footprint,
        trait_id: &'static str,
        impl_id: &'static str,
        target: &'static str,
        members: Vec<Definition>,
        id: &str,
        clause: &str,
    ) -> Result<Self> {
        let mut catalog = Catalog::standard();
        for member in &members {
            catalog.declare(member)?;
        }
        let ensures = Profile::new(catalog).definition(id, clause)?;
        Ok(Self {
            footprint,
            trait_id,
            impl_id,
            target,
            members,
            ensures,
        })
    }
}
