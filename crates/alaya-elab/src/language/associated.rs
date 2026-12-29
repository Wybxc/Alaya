//! Specialize a trait's own laws with the selected mathematical definitions.
//! The result is an ordinary book of closed mathematical signatures.
use super::{Book, Law, Profile, calls::Context, lower};
use crate::{
    Definition, Result,
    logic::{error, message},
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use syn::{Item, Signature};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Associated {
    /// Signatures come from the trait, even when a concrete impl repeats them.
    pub signatures: Vec<String>,
    pub value: String,
    pub members: Vec<Definition>,
}

impl Associated {
    pub fn elaborate(
        &self,
        name: &str,
        text: &str,
        profile: &Profile,
        imports: &[Law],
    ) -> Result<(Book, Vec<Law>)> {
        let local = profile.with_instance(&self.value, &self.members)?;
        let mut src = syn::parse_file(text).map_err(message)?;
        let [Item::Mod(module)] = src.items.as_mut_slice() else {
            return Err("expected one implementation".into());
        };
        module.ident = syn::parse_str(name).map_err(message)?;
        let Some((_, items)) = &mut module.content else {
            return Err("expected an inline implementation".into());
        };
        // Use the original implementation as source. Ghost definitions were
        // already collected as typed terms, so only law bodies become programs.
        items.retain_mut(|item| match item {
            Item::Type(t) if t.ident == "Value" => false,
            Item::Fn(f) if f.attrs.iter().any(|a| a.path().is_ident("ghost")) => false,
            Item::Fn(f) if f.attrs.iter().any(|a| a.path().is_ident("law")) => {
                f.attrs
                    .retain(|a| !a.path().is_ident("law") && !a.path().is_ident("doc"));
                f.vis = syn::parse_quote!(pub);
                true
            }
            _ => true,
        });
        let expected = self.expected(&Context::for_module(&local, imports))?;
        let required = expected.values().cloned().collect();
        let book = lower::elaborate_in(&src, &local, imports, Some(expected))?;
        Ok((book, required))
    }

    /// Reconstruct a client expectation from the selected Rust implementation,
    /// independently of any on-disk proof interface.
    pub fn required(&self, profile: &Profile, name: &str) -> Result<Law> {
        let local = profile.with_instance(&self.value, &self.members)?;
        self.expected(&Context::for_module(&local, &[]))?
            .remove(name)
            .ok_or_else(|| format!("missing associated law {name}"))
    }

    fn expected(&self, scope: &Context<'_>) -> Result<BTreeMap<String, Law>> {
        let mut laws = BTreeMap::new();
        for text in &self.signatures {
            let sig: Signature = syn::parse_str(text).map_err(message)?;
            if !sig.generics.params.is_empty() {
                return Err(error(&sig, "expected a monomorphic associated law"));
            }
            let name = sig.ident.to_string();
            let law = scope.clone().header(&sig, name.clone())?;
            if laws.insert(name, law).is_some() {
                return Err(error(&sig, "duplicate associated law"));
            }
        }
        Ok(laws)
    }
}
