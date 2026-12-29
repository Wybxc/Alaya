//! Separate a trait's fixed promises from each implementation's ghost definitions.
//! Only the binding of Rust places to mathematical parameters lives here.
use super::{Tokens, binding, expression};
use alaya_core::{
    Catalog, Definition,
    math::{Profile, quote_definition},
};
use quote::{format_ident, quote};
use serde_json::json;
use std::collections::BTreeSet;
use syn::visit_mut::{self, VisitMut};
use syn::{Attribute, Error, Expr, FnArg, Ident, Item, Result, ReturnType, Signature, parse_quote};

mod laws;
pub(super) use laws::marker as law_marker;

fn ghost(attrs: &[Attribute]) -> bool {
    matches!(attrs, [a] if a.path().is_ident("ghost") && matches!(a.meta, syn::Meta::Path(_)))
}

fn member(sig: &Signature) -> Result<Tokens> {
    let name = &sig.ident;
    let mut args = Vec::new();
    for input in &sig.inputs {
        let FnArg::Typed(a) = input else {
            return Err(Error::new_spanned(
                input,
                "ghost members receive mathematical arguments",
            ));
        };
        binding(&a.pat)?;
        args.push(&a.ty);
    }
    let ReturnType::Type(_, ret) = &sig.output else {
        return Err(Error::new_spanned(
            sig,
            "ghost member needs a mathematical result type",
        ));
    };
    let inputs = &sig.inputs;
    if *sig != parse_quote!(fn #name(#inputs) -> #ret) {
        return Err(Error::new_spanned(sig, "unsupported ghost signature"));
    }
    Ok(quote!(fn #name() -> ::alaya::spec::contract::Ghost<fn(#(#args),*) -> #ret>))
}

/// Bind executable arguments to the positions of the interpreted contract.
enum Call<'a> {
    Field(&'a Ident),
    Words(Vec<&'a Ident>),
}

impl<'a> Call<'a> {
    fn read(sig: &'a Signature) -> Result<Self> {
        let params = sig
            .inputs
            .iter()
            .map(|input| match input {
                FnArg::Typed(a) => binding(&a.pat),
                _ => Err(Error::new_spanned(input, "expected an explicit operand")),
            })
            .collect::<Result<Vec<_>>>()?;
        if params.iter().any(|p| *p == "result") {
            return Err(Error::new_spanned(
                sig,
                "result is reserved for the return value",
            ));
        }
        if matches!(&sig.output, ReturnType::Type(_, ty)
            if matches!(ty.as_ref(), syn::Type::Reference(r) if r.mutability.is_some()))
        {
            let [p] = params.as_slice() else {
                return Err(Error::new_spanned(
                    sig,
                    "a returned field needs one mutable owner",
                ));
            };
            Ok(Self::Field(p))
        } else {
            Ok(Self::Words(params))
        }
    }
}

struct Clause {
    field: bool,
    inputs: Vec<usize>,
    parameters: Signature,
    body: Expr,
}

struct Places<'a> {
    call: Call<'a>,
    owner: &'a Ident,
    projections: BTreeSet<usize>,
    error: Option<Error>,
}

impl VisitMut for Places<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Call::Field(p) = self.call {
            if *e == parse_quote!(result.entry) {
                *e = parse_quote!(__chosen);
                return;
            }
            if let Expr::Field(field) = e
                && *field.base == parse_quote!(#p.entry)
                && let syn::Member::Unnamed(i) = &field.member
            {
                self.projections.insert(i.index as usize);
                let name = format_ident!("__entry_{}", i.index);
                *e = parse_quote!(#name);
                return;
            }
        }
        visit_mut::visit_expr_mut(self, e);
    }

    fn visit_ident_mut(&mut self, ident: &mut Ident) {
        if ident == "Self" {
            *ident = self.owner.clone();
        } else if ident == "__chosen" || ident.to_string().starts_with("__entry_") {
            self.error = Some(Error::new_spanned(ident, "reserved contract binder"));
        }
    }
}

// One elaboration supplies the compiler descriptor and the public Rust
// constructor. Neither needs to parse the original mathematical expression.
fn emit(
    profile: &Profile,
    key: &str,
    sig: &Signature,
    body: &Expr,
) -> Result<(Tokens, Definition)> {
    let def = profile
        .definition_ast(key, sig, body)
        .map_err(|e| Error::new_spanned(body, e))?;
    Ok((quote_definition(&parse_quote!(::alaya), &def), def))
}

fn clause(owner: &Ident, sig: &Signature, attrs: &[Attribute]) -> Result<Clause> {
    let call = Call::read(sig)?;
    let mut field = false;
    let mut condition = None;
    for attr in attrs {
        if !attr.path().is_ident("ensures") {
            return Err(Error::new_spanned(attr, "expected a method postcondition"));
        }
        let e = attr.parse_args_with(alaya_core::math::formula::proposition)?;
        if let Call::Field(p) = call
            && e == parse_quote!(field_of(result, #p))
        {
            if field {
                return Err(Error::new_spanned(attr, "duplicate field guarantee"));
            }
            field = true;
        } else if condition.replace(e).is_some() {
            return Err(Error::new_spanned(attr, "combine pure conditions with &&"));
        }
    }
    let Some(mut e) = condition else {
        return Err(Error::new_spanned(sig, "expected a pure postcondition"));
    };
    if matches!(call, Call::Field(_)) && !field {
        return Err(Error::new_spanned(
            sig,
            "a returned field requires field_of(result, input)",
        ));
    }
    let mut places = Places {
        call,
        owner,
        projections: BTreeSet::new(),
        error: None,
    };
    places.visit_expr_mut(&mut e);
    if let Some(err) = places.error {
        return Err(err);
    }
    // Preserve the field numbers even when the Rust type is an alias or
    // the clause only mentions a subset of its fields. rustc checks shape.
    let (inputs, args) = match places.call {
        Call::Field(_) => {
            let inputs: Vec<_> = places.projections.into_iter().collect();
            let names = inputs.iter().map(|i| format_ident!("__entry_{}", i));
            let args = quote!(#(#names: Int,)* __chosen: Int);
            (inputs, args)
        }
        Call::Words(names) => (
            (0..names.len()).collect(),
            quote!(#(#names: Int,)* result: Int),
        ),
    };
    let id = &sig.ident;
    Ok(Clause {
        field,
        inputs,
        parameters: parse_quote!(fn #id(#args) -> Prop),
        body: e,
    })
}

fn interface(t: syn::ItemTrait) -> Result<Tokens> {
    let name = &t.ident;
    let vis = &t.vis;
    let docs = &t.attrs;
    if !docs.iter().all(|attr| attr.path().is_ident("doc"))
        || !t.generics.params.is_empty()
        || t.generics.where_clause.is_some()
        || t.unsafety.is_some()
        || t.auto_token.is_some()
        || !t.supertraits.is_empty()
        || t.restriction.is_some()
    {
        return Err(Error::new_spanned(
            t,
            "expected a plain specification trait",
        ));
    }
    if t.items
        .iter()
        .any(|i| matches!(i, syn::TraitItem::Fn(f) if laws::marked(&f.attrs)))
    {
        return laws::interface(t);
    }
    // Register all member types before elaborating clauses, independent of item order.
    let mut profile = Profile::new(Catalog::standard());
    let mut members = Vec::new();
    let mut declarations = Vec::new();
    let mut methods = Vec::new();
    for item in t.items {
        let syn::TraitItem::Fn(mut f) = item else {
            return Err(Error::new_spanned(
                item,
                "expected a ghost member or contracted method",
            ));
        };
        if f.default.is_some() {
            return Err(Error::new_spanned(
                f,
                "default implementations are not verified",
            ));
        }
        let (docs, attrs): (Vec<_>, Vec<_>) =
            f.attrs.into_iter().partition(|a| a.path().is_ident("doc"));
        f.attrs = attrs;
        let sig = &f.sig;
        let id = &sig.ident;
        if ghost(&f.attrs) {
            profile
                .declare_signature(&format!("{name}.{id}"), sig)
                .map_err(|e| Error::new_spanned(sig, e))?;
            members.push(id.clone());
            let decl = member(sig)?;
            declarations.push(quote!(#(#docs)* #decl;));
        } else {
            let condition = clause(name, sig, &f.attrs)?;
            declarations.push(quote!(#(#docs)* #sig;));
            methods.push((id.clone(), condition));
        }
    }
    if methods.is_empty() {
        return Err(Error::new_spanned(name, "expected a contracted method"));
    }
    // A companion captures the trait's clauses outside the overridable impl.
    let companion = format_ident!("{}Spec", name);
    let mut builders = Vec::new();
    let order: Vec<_> = members.iter().map(ToString::to_string).collect();
    let mut schema = json!({"members":order, "methods":{}});
    for (
        id,
        Clause {
            field,
            inputs,
            parameters,
            body,
        },
    ) in methods
    {
        let (condition, ensures) = emit(&profile, &format!("{name}.{id}"), &parameters, &body)?;
        let (footprint, resource) = if field {
            (quote!(FieldOf), "fieldOf")
        } else {
            (quote!(Value), "value")
        };
        schema["methods"][id.to_string()] =
            json!({"footprint":resource, "inputs":inputs, "ensures":ensures});
        builders.push(quote! {
            #vis fn #id<T: #name>() -> ::alaya::spec::contract::Result<::alaya::spec::contract::Method> {
                ::alaya::spec::contract::Method::new(
                    ::alaya::spec::contract::Footprint::#footprint,
                    concat!(module_path!(), "::", stringify!(#name)),
                    <T as #name>::__ALAYA_IMPL,
                    ::std::vec![#(#inputs),*],
                    ::std::vec![#(<T as #name>::#members().definition()),*], #condition)
            }
        });
    }
    let schema = schema.to_string();
    Ok(quote! {
        #(#docs)*
        #vis trait #name {
            #[doc(hidden)] const __ALAYA_TRAIT: &'static str = #schema;
            #[doc(hidden)] const __ALAYA_MEMBERS: &'static str;
            #[doc(hidden)] const __ALAYA_IMPL: &'static str;
            #(#declarations)*
        }
        #vis struct #companion;
        impl #companion { #(#builders)* }
    })
}

fn implementation(i: syn::ItemImpl, body: Option<&proc_macro2::Group>) -> Result<Tokens> {
    let Some((None, path, _)) = &i.trait_ else {
        return Err(Error::new_spanned(i, "expected a trait implementation"));
    };
    let ty = &i.self_ty;
    if !i.attrs.is_empty()
        || i.unsafety.is_some()
        || i.defaultness.is_some()
        || !i.generics.params.is_empty()
        || i.generics.where_clause.is_some()
        || !matches!(ty.as_ref(), syn::Type::Path(p) if p.path.get_ident().is_some() && p.qself.is_none())
    {
        return Err(Error::new_spanned(
            i,
            "expected a concrete named implementation",
        ));
    }
    if i.items
        .iter()
        .any(|item| matches!(item, syn::ImplItem::Fn(f) if laws::marked(&f.attrs)))
    {
        let group = body.ok_or_else(|| Error::new_spanned(&i, "expected impl body"))?;
        return laws::implementation(&i, path, group);
    }
    let Some(owner) = path.get_ident() else {
        return Err(Error::new_spanned(path, "use the declared trait name"));
    };
    let mut items = Vec::new();
    let mut dictionary = json!({});
    for item in &i.items {
        let syn::ImplItem::Fn(f) = item else {
            return Err(Error::new_spanned(
                item,
                "expected a ghost definition or a forwarding method",
            ));
        };
        let id = &f.sig.ident;
        if ghost(&f.attrs) {
            let decl = member(&f.sig)?;
            let key = format!("{owner}.{id}");
            let mut pure = f.clone();
            pure.attrs.clear();
            let body = expression(&pure)?;
            let (def, definition) =
                emit(&Profile::new(Catalog::standard()), &key, &pure.sig, body)?;
            dictionary[id.to_string()] = json!(definition);
            items.push(quote! {
                #decl { ::alaya::spec::contract::Ghost::new(#def) }
            });
        } else {
            if !f.attrs.iter().all(|a| a.path().is_ident("doc")) {
                return Err(Error::new_spanned(
                    f,
                    "method guarantees belong to the trait",
                ));
            }
            // Keep ordinary Rust intact. Only the compiler adapter can
            // resolve the selected function and verify actual MIR operands.
            items.push(quote!(#f));
        }
    }
    let dictionary = dictionary.to_string();
    Ok(quote! {
        impl #owner for #ty {
            const __ALAYA_MEMBERS: &'static str = #dictionary;
            const __ALAYA_IMPL: &'static str = concat!(module_path!(), "::", stringify!(#ty));
            #(#items)*
        }
    })
}

pub(super) fn expand(item: Item, body: Option<&proc_macro2::Group>) -> Result<Tokens> {
    match item {
        Item::Trait(t) => interface(t),
        Item::Impl(i) => implementation(i, body),
        _ => Err(Error::new_spanned(
            item,
            "expected a trait model or trait implementation",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expand(item: Item) -> Result<Tokens> {
        super::expand(item, None)
    }

    #[test]
    fn check_clauses_against_member_types_before_erasing_the_syntax() {
        let valid = parse_quote! {
            trait Order {
                #[ensures(Self::holds(x, result))]
                fn bound(x: i32, y: i32) -> i32;
                #[ghost] fn holds(x: Int, result: Int) -> Prop;
            }
        };
        expand(valid).unwrap();
        let wrong_sort = parse_quote! {
            trait Order {
                #[ensures(Self::holds(x, result))]
                fn bound(x: i32, y: i32) -> i32;
                #[ghost] fn holds(x: Nat, result: Int) -> Prop;
            }
        };
        let wrong_body = parse_quote! {
            impl Order for Max {
                #[ghost] fn holds(x: Int, result: Int) -> Prop { x }
                fn bound(x: i32, y: i32) -> i32 { ::ops::max(x, y) }
            }
        };
        assert!(expand(wrong_sort).is_err());
        assert!(expand(wrong_body).is_err());
    }

    #[test]
    fn methods_cannot_drop_resources_or_change_the_promise_in_an_impl() {
        let missing_field = parse_quote! {
            trait Pick {
                #[ensures(result.entry == p.entry.0)]
                fn pick(p: &mut (i32, i32)) -> &mut i32;
            }
        };
        let weaker = parse_quote! {
            impl Pick for Left {
                #[ensures(result.entry == result.entry)]
                fn pick(p: &mut (i32, i32)) -> &mut i32 { ::ops::left(p) }
            }
        };
        for input in [missing_field, weaker] {
            assert!(expand(input).is_err());
        }
    }
}
