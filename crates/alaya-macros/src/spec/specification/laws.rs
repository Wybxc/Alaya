//! A mathematical trait owns its statements. An implementation supplies
//! checked ghost definitions and proof bodies, never a replacement schema.
use super::{emit, expression, ghost, member};
use crate::spec::Tokens;
use alaya_elab::{Catalog, math::Profile};
use quote::{ToTokens, format_ident, quote};
use syn::{Attribute, Error, Ident, ImplItem, ItemImpl, ItemTrait, Result, TraitItem, Type};

pub(super) fn marked(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| a.path().is_ident("law"))
}

fn tags(attrs: &[Attribute]) -> Vec<Attribute> {
    attrs
        .iter()
        .filter(|a| !a.path().is_ident("doc"))
        .cloned()
        .collect()
}

fn law(attrs: &[Attribute]) -> bool {
    matches!(attrs, [a] if a.path().is_ident("law") && matches!(a.meta, syn::Meta::Path(_)))
}

pub(in crate::spec) fn marker(id: &Ident) -> Ident {
    format_ident!("__ALAYA_LAW_{id}")
}

pub(super) fn interface(t: ItemTrait) -> Result<Tokens> {
    let name = &t.ident;
    let vis = &t.vis;
    let docs = &t.attrs;
    let mut signatures = Vec::new();
    let mut entries = Vec::new();
    let mut value = false;
    for item in &t.items {
        if let TraitItem::Type(d) = item
            && d.ident == "Value"
            && d.generics.params.is_empty()
            && d.default.is_none()
            && !value
        {
            entries.push(quote!(#d));
            value = true;
            continue;
        }
        let TraitItem::Fn(f) = item else {
            return Err(Error::new_spanned(
                item,
                "expected type Value, a ghost member or a law",
            ));
        };
        if f.default.is_some() {
            return Err(Error::new_spanned(
                f,
                "give the proof in the implementation",
            ));
        }
        let attrs = tags(&f.attrs);
        if ghost(&attrs) {
            let sig = member(&f.sig)?;
            entries.push(quote!(#sig;));
        } else if law(&attrs) {
            signatures.push(f.sig.to_token_stream().to_string());
            let key = marker(&f.sig.ident);
            // A Rust item for each law makes missing and extra implementations
            // errors in ordinary cargo check. Its value has no proof authority.
            entries.push(quote! {
                #[doc(hidden)]
                #[allow(non_upper_case_globals)]
                const #key: ();
            });
        } else {
            return Err(Error::new_spanned(
                f,
                "a mathematical trait contains #[ghost] and #[law] members",
            ));
        }
    }
    if !value {
        return Err(Error::new_spanned(
            name,
            "declare the associated type Value",
        ));
    }
    let schema = serde_json::to_string(&signatures).unwrap();
    Ok(quote! {
        #(#docs)*
        #vis trait #name {
            #[doc(hidden)] const __ALAYA_STATEMENTS: &'static str = #schema;
            #[doc(hidden)] const __ALAYA_DEFINITIONS: &'static str;
            #[doc(hidden)] const __ALAYA_PROOFS: &'static str;
            #[doc(hidden)] const __ALAYA_FILE: &'static str;
            #(#entries)*
        }
    })
}

pub(super) fn implementation(
    i: &ItemImpl,
    owner: &syn::Path,
    body: &proc_macro2::Group,
) -> Result<Tokens> {
    if owner.segments.iter().any(|s| !s.arguments.is_empty()) {
        return Err(Error::new_spanned(
            owner,
            "expected a concrete mathematical trait",
        ));
    }
    let ty = &i.self_ty;
    let Some(value) = i.items.iter().find_map(|item| match item {
        ImplItem::Type(d) if d.ident == "Value" => Some(d),
        _ => None,
    }) else {
        return Err(Error::new_spanned(i, "expected type Value = Int or Nat"));
    };
    let Type::Path(sort) = &value.ty else {
        return Err(Error::new_spanned(
            value,
            "expected a mathematical value type",
        ));
    };
    let sort = &sort.path.segments.last().unwrap().ident;
    let mut definitions = Vec::new();
    let mut items = Vec::new();
    let profile = Profile::new(Catalog::standard())
        .with_instance(&sort.to_string(), &[])
        .map_err(|e| Error::new_spanned(sort, e))?;
    for item in &i.items {
        if let ImplItem::Type(t) = item {
            items.push(quote!(#t));
            continue;
        }
        let ImplItem::Fn(f) = item else {
            return Err(Error::new_spanned(
                item,
                "expected a ghost definition or a law proof",
            ));
        };
        let attrs = tags(&f.attrs);
        let mut pure = f.clone();
        pure.attrs.clear();
        let id = &f.sig.ident;
        if ghost(&attrs) {
            let sig = member(&pure.sig)?;
            let (def, term) = emit(
                &profile,
                &format!("Self.{id}"),
                &pure.sig,
                expression(&pure)?,
            )?;
            definitions.push(term);
            items.push(quote!(#sig { ::alaya::spec::contract::Ghost::new(#def) }));
        } else if law(&attrs) && matches!(f.vis, syn::Visibility::Inherited) {
            let key = marker(id);
            items.push(quote! {
                #[allow(non_upper_case_globals)]
                const #key: () = ();
            });
        } else {
            return Err(Error::new_spanned(f, "expected #[ghost] or #[law]"));
        }
    }
    // Retain the input token positions for proof diagnostics. The compiler
    // supplies the canonical trait name even when the author uses an alias.
    let label = &owner.segments.last().unwrap().ident;
    let book = crate::module_source(&syn::Visibility::Inherited, label, body);
    let definitions = serde_json::to_string(&definitions).unwrap();
    Ok(quote! {
        impl #owner for #ty {
            const __ALAYA_DEFINITIONS: &'static str = #definitions;
            const __ALAYA_PROOFS: &'static str = #book;
            const __ALAYA_FILE: &'static str = file!();
            #(#items)*
        }
    })
}
