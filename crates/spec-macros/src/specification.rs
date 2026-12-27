//! Separate a trait's fixed promises from each implementation's ghost definitions.
//! Only the binding of Rust places to mathematical parameters lives here.
use super::{Tokens, binding, expression};
use quote::{format_ident, quote};
use syn::visit_mut::{self, VisitMut};
use syn::{Attribute, Error, Expr, FnArg, Ident, Item, Result, ReturnType, Signature, parse_quote};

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
    Ok(quote!(fn #name() -> ::svr_spec::contract::Ghost<fn(#(#args),*) -> #ret>))
}

/// Bind executable arguments to the positions of the interpreted contract.
enum Call<'a> {
    Field(&'a Ident),
    Words(&'a Ident, &'a Ident),
}

impl<'a> Call<'a> {
    fn read(sig: &'a Signature) -> Result<Self> {
        let id = &sig.ident;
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
        match params.as_slice() {
            [p] if *sig == parse_quote!(fn #id(#p: &mut (i32, i32)) -> &mut i32) => {
                Ok(Self::Field(p))
            }
            [a, b] if a != b && *sig == parse_quote!(fn #id(#a: i32, #b: i32) -> i32) => {
                Ok(Self::Words(a, b))
            }
            _ => Err(Error::new_spanned(
                sig,
                "expected a pair selector or binary i32 operation",
            )),
        }
    }

    fn operands(&self) -> Tokens {
        match self {
            Self::Field(p) => quote!(#p),
            Self::Words(a, b) => quote!(#a, #b),
        }
    }
}

struct Places<'a> {
    call: Call<'a>,
    owner: &'a Ident,
    error: Option<Error>,
}

impl VisitMut for Places<'_> {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if let Call::Field(p) = self.call {
            for (place, name) in [
                (parse_quote!(#p.entry.0), parse_quote!(__left)),
                (parse_quote!(#p.entry.1), parse_quote!(__right)),
                (parse_quote!(result.entry), parse_quote!(__chosen)),
            ] {
                if *e == place {
                    *e = name;
                    return;
                }
            }
        }
        visit_mut::visit_expr_mut(self, e);
    }

    fn visit_ident_mut(&mut self, ident: &mut Ident) {
        if ident == "Self" {
            *ident = self.owner.clone();
        } else if matches!(
            ident.to_string().as_str(),
            "__left" | "__right" | "__chosen"
        ) {
            self.error = Some(Error::new_spanned(ident, "reserved contract binder"));
        }
    }
}

fn clause(owner: &Ident, sig: &Signature, attrs: &[Attribute]) -> Result<(Tokens, String)> {
    let call = Call::read(sig)?;
    let mut field = false;
    let mut condition = None;
    for attr in attrs {
        if !attr.path().is_ident("ensures") {
            return Err(Error::new_spanned(attr, "expected a method postcondition"));
        }
        let e: Expr = attr.parse_args()?;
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
    let (footprint, args) = match call {
        Call::Field(_) if !field => {
            return Err(Error::new_spanned(
                sig,
                "a selector must guarantee field_of(result, input)",
            ));
        }
        Call::Field(_) => (
            quote!(FieldOf),
            quote!(__left: Int, __right: Int, __chosen: Int),
        ),
        Call::Words(a, b) => (quote!(Value), quote!(#a: Int, #b: Int, result: Int)),
    };
    let mut places = Places {
        call,
        owner,
        error: None,
    };
    places.visit_expr_mut(&mut e);
    if let Some(err) = places.error {
        return Err(err);
    }
    let id = &sig.ident;
    Ok((footprint, quote!(fn #id(#args) -> Prop { #e }).to_string()))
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
            members.push(id.clone());
            let decl = member(sig)?;
            declarations.push(quote!(#(#docs)* #decl;));
        } else {
            let condition = clause(name, sig, &f.attrs)?;
            let target = format_ident!("__SVR_{}", id.to_string().to_uppercase());
            declarations.push(quote!(#(#docs)* #sig; #[doc(hidden)] const #target: &'static str;));
            methods.push((id.clone(), target, condition));
        }
    }
    if methods.is_empty() {
        return Err(Error::new_spanned(name, "expected a contracted method"));
    }
    // A companion captures the trait's clauses outside the overridable impl.
    let companion = format_ident!("{}Spec", name);
    let builders = methods.iter().map(|(id, target, (footprint, condition))| {
        let key = format!("{name}.{id}");
        quote! {
            #vis fn #id<T: #name>() -> ::svr_spec::contract::Result<::svr_spec::contract::Method> {
                ::svr_spec::contract::Method::new(
                    ::svr_spec::contract::Footprint::#footprint,
                    concat!(module_path!(), "::", stringify!(#name)),
                    <T as #name>::__SVR_IMPL, <T as #name>::#target,
                    vec![#(<T as #name>::#members().definition()?),*], #key, #condition)
            }
        }
    });
    Ok(quote! {
        #(#docs)*
        #vis trait #name {
            #[doc(hidden)] const __SVR_IMPL: &'static str;
            #(#declarations)*
        }
        #vis struct #companion;
        impl #companion { #(#builders)* }
    })
}

fn implementation(i: syn::ItemImpl) -> Result<Tokens> {
    let Some((None, path, _)) = &i.trait_ else {
        return Err(Error::new_spanned(i, "expected a trait implementation"));
    };
    let ty = &i.self_ty;
    let Some(owner) = path.get_ident() else {
        return Err(Error::new_spanned(path, "use the declared trait name"));
    };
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
    let mut items = Vec::new();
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
            expression(&pure)?;
            let source = quote!(#pure).to_string();
            items.push(quote! {
                #decl { ::svr_spec::contract::Ghost::new(#key, #source) }
            });
        } else {
            let param = Call::read(&f.sig)?.operands();
            let body = expression(f)?;
            let Expr::Call(call) = body else {
                return Err(Error::new_spanned(
                    body,
                    "expected a direct call to the verified method",
                ));
            };
            let Expr::Path(target) = &*call.func else {
                return Err(Error::new_spanned(
                    body,
                    "expected a qualified function path",
                ));
            };
            let names = &target.path.segments;
            if names.len() != 2
                || target.path.leading_colon.is_none()
                || target.qself.is_some()
                || !target.attrs.is_empty()
                || names.iter().any(|s| !s.arguments.is_empty())
                || *body != parse_quote!(#target(#param))
            {
                return Err(Error::new_spanned(
                    body,
                    "forward the original arguments in order to ::crate_name::function",
                ));
            }
            let public = format!("{}::{}", names[0].ident, names[1].ident);
            let slot = format_ident!("__SVR_{}", id.to_string().to_uppercase());
            items.push(quote!(#f const #slot: &'static str = #public;));
        }
    }
    Ok(quote! {
        impl #owner for #ty {
            const __SVR_IMPL: &'static str = concat!(module_path!(), "::", stringify!(#ty));
            #(#items)*
        }
    })
}

pub(crate) fn expand(item: Item) -> Result<Tokens> {
    match item {
        Item::Trait(t) => interface(t),
        Item::Impl(i) => implementation(i),
        _ => Err(Error::new_spanned(
            item,
            "expected a trait or trait implementation",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let swapped = parse_quote! {
            impl Choose for Larger {
                fn choose(x: i32, y: i32) -> i32 { ::ops::choose(y, x) }
            }
        };
        for input in [missing_field, weaker, swapped] {
            assert!(expand(input).is_err());
        }
    }
}
