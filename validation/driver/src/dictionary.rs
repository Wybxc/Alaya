//! A trait owns its promises, an implementation supplies its ghost members.
//! Read both from the selected definitions after Rust has checked the impl.
use alaya::{Catalog, Definition, Ty};
use cargo_alaya::Check;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::TyCtxt;
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Deserialize)]
struct Trait {
    members: Vec<String>,
    methods: BTreeMap<String, Clause>,
}

#[derive(Deserialize)]
struct Clause {
    footprint: String,
    ensures: Definition,
}

fn metadata<T: DeserializeOwned>(tcx: TyCtxt<'_>, owner: DefId, key: &str) -> Check<T> {
    let text = cargo_alaya::project::literal(tcx, owner, key)?;
    serde_json::from_str(&text).map_err(|e| format!("{key}: {e}"))
}

pub(super) struct Dictionary {
    methods: BTreeMap<String, Clause>,
    members: Vec<Definition>,
    catalog: Catalog,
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
        Ok(Self {
            methods: schema.methods,
            members,
            catalog,
        })
    }

    pub fn method(&self, owner: &str, ty: &str, name: &str) -> Check<Value> {
        let clause = self
            .methods
            .get(name)
            .ok_or_else(|| format!("missing clause for {owner}::{name}"))?;
        self.catalog.clone().declare(&clause.ensures)?;
        if clause.ensures.result != Ty::Prop {
            return Err("a method guarantee must be a proposition".into());
        }
        Ok(json!({
            "traitId":owner, "implId":ty, "members":self.members,
            "footprint":clause.footprint, "ensures":clause.ensures,
        }))
    }
}
