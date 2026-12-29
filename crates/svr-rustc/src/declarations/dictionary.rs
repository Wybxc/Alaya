//! A trait owns its promises, an implementation supplies its ghost members.
//! Read both from the selected definitions after Rust has checked the impl.
use crate::{Check, layout::Shape, spec::contract::select_result};
use alaya_elab::{Catalog, Definition, Ty};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use serde::{Deserialize, de::DeserializeOwned};
use std::collections::{BTreeMap, HashMap};
use svr_ir::{
    cfg::ExtractedBody,
    contract::{ExtractedClause, Logical, Predicate, PredicateSource, Scalar},
    extraction::MethodContract,
};

#[derive(Deserialize)]
struct Trait {
    members: Vec<String>,
    methods: BTreeMap<String, Clause>,
}

#[derive(Deserialize)]
struct Clause {
    inputs: Vec<usize>,
    footprint: String,
    ensures: Definition,
}

fn metadata<T: DeserializeOwned>(tcx: TyCtxt<'_>, owner: DefId, key: &str) -> Check<T> {
    let text = super::literal(tcx, owner, key)?;
    serde_json::from_str(&text).map_err(|e| format!("{key}: {e}"))
}

pub struct Dictionary {
    methods: BTreeMap<String, Clause>,
    members: Vec<Definition>,
}

impl Dictionary {
    pub fn read(tcx: TyCtxt<'_>, owner: DefId, implementation: DefId) -> Check<Self> {
        let schema: Trait = metadata(tcx, owner, "__ALAYA_TRAIT")?;
        let mut defs: BTreeMap<String, Definition> =
            metadata(tcx, implementation, "__ALAYA_MEMBERS")?;
        let mut catalog = Catalog::standard();
        let mut members = Vec::new();
        for key in schema.members {
            let def = defs
                .remove(&key)
                .ok_or_else(|| format!("missing ghost member {key}"))?;
            catalog.declare(&def)?;
            members.push(def);
        }
        if !defs.is_empty() {
            return Err("unexpected ghost member".into());
        }
        if schema.methods.is_empty() {
            return Err("missing method promises".into());
        }
        for (name, clause) in &schema.methods {
            catalog.clone().declare(&clause.ensures)?;
            if clause.ensures.result != Ty::Prop
                || clause.ensures.args.len() != clause.inputs.len() + 1
                || !clause.ensures.args.iter().all(|ty| ty == &Ty::int())
            {
                return Err(format!("invalid method guarantee for {name}"));
            }
        }
        Ok(Self {
            methods: schema.methods,
            members,
        })
    }

    pub fn method(&self, owner: &str, ty: &str, name: &str) -> Check<MethodContract> {
        let clause = self
            .methods
            .get(name)
            .ok_or_else(|| format!("missing clause for {owner}::{name}"))?;
        Ok(MethodContract {
            trait_id: owner.to_owned(),
            impl_id: ty.to_owned(),
            members: self.members.clone(),
            footprint: clause.footprint.clone(),
            inputs: clause.inputs.clone(),
            ensures: clause.ensures.clone(),
        })
    }
}

pub(crate) struct Guarantee {
    clause: Clause,
    definitions: Vec<Definition>,
}

impl Guarantee {
    /// Instantiate the declared predicate at the entry arguments and
    /// actual result. A field loan reads its value from the final owner.
    pub(crate) fn apply(
        &self,
        args: &[Shape],
        result: &Shape,
        body: &ExtractedBody,
    ) -> Check<Vec<ExtractedClause>> {
        let clause = &self.clause;
        if !matches!(result, Shape::Int { .. }) {
            return Err("a mathematical integer result is required".into());
        }
        let claim = |cell: usize| {
            let operands = clause
                .inputs
                .iter()
                .copied()
                .chain([cell])
                .map(Scalar::Slot)
                .collect::<Vec<_>>();
            vec![ExtractedClause::Logical(Logical::Predicate(
                PredicateSource::Inline(Predicate(self.definitions.clone())),
                operands,
            ))]
        };
        match clause.footprint.as_str() {
            "value"
                if !body.signature.result.is_reference()
                    && !body.signature.parameters.iter().any(|p| p.is_reference())
                    && args.iter().all(|a| matches!(a, Shape::Int { .. }))
                    && clause.inputs.iter().copied().eq(0..args.len()) =>
            {
                Ok(claim(args.len()))
            }
            "fieldOf" if body.signature.result.is_reference() => {
                let [Shape::Tuple(fields)] = args else {
                    return Err("field_of expects a mutable tuple".into());
                };
                if fields.iter().any(|f| f != result)
                    || clause.inputs.iter().any(|i| *i >= fields.len())
                {
                    return Err("invalid field_of argument or projection".into());
                }
                let width = fields.len();
                select_result(width, (0..width).map(|i| claim(width + 1 + i)).collect())
            }
            _ => Err("trait contract does not match the executable signature".into()),
        }
    }
}

/// Index obligations by rustc's actual implementation item. Always read
/// the promise from the trait, even if the impl overrides its metadata.
pub(crate) fn guarantees(tcx: TyCtxt<'_>) -> Check<HashMap<DefId, Guarantee>> {
    let mut result = HashMap::new();
    for (&owner, impls) in tcx.all_local_trait_impls(()) {
        if !super::is_contract(tcx, owner) {
            continue;
        }
        for &imp in impls {
            let dict = Dictionary::read(tcx, owner, imp.to_def_id())?;
            for (name, clause) in dict.methods {
                let item = tcx
                    .associated_items(imp)
                    .in_definition_order()
                    .find(|a| a.is_fn() && a.name().as_str() == name)
                    .ok_or_else(|| format!("missing implementation of {name}"))?;
                if item.trait_item_def_id().is_none() {
                    return Err(format!("missing trait method {name}"));
                }
                let mut definitions = dict.members.clone();
                definitions.push(clause.ensures.clone());
                result.insert(
                    item.def_id,
                    Guarantee {
                        clause,
                        definitions,
                    },
                );
            }
        }
    }
    Ok(result)
}
