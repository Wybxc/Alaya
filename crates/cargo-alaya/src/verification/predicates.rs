//! A factory is resolved by identity in this build, including local uses.
use super::Registry;
use crate::Check;
use alaya::{language::resolution, math::Profile};
use svr_ir::contract::{Predicate, PredicateSource};

pub(super) fn bind<'a>(
    source: PredicateSource,
    count: usize,
    registry: &Registry<'_>,
    profile: impl FnOnce() -> Check<&'a Profile>,
) -> Check<Predicate> {
    match source {
        PredicateSource::Inline(predicate) => Ok(predicate),
        PredicateSource::Item { identity, path } => {
            let (_, report) = registry
                .math
                .get(&identity)
                .filter(|(name, _)| *name == path)
                .ok_or_else(|| {
                    format!("{path} needs a #[logic] definition from this Cargo build")
                })?;
            resolution::integer_predicate(count, report.definitions(), &path, profile()?)
                .map(Predicate)
        }
    }
}
