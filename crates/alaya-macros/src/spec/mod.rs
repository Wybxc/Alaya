//! Verification-only projections, ownership, and trait specifications.

mod function;
pub(super) mod loops;
mod operation;
mod specification;

/// Expand the full set of clauses once, irrespective of their ordering.
pub(super) fn clause(kind: &str, args: TokenStream, item: TokenStream) -> TokenStream {
    let name = syn::Ident::new(kind, proc_macro2::Span::call_site());
    let args = Tokens::from(args);
    syn::parse(item)
        .and_then(|mut f: syn::ItemFn| {
            f.attrs.insert(0, parse_quote!(#[#name(#args)]));
            function::expand(f)
        })
        .unwrap_or_else(Error::into_compile_error)
        .into()
}

use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::quote;
use syn::{Error, Expr, FnArg, Ident, ImplItemFn, Pat, Result, Stmt, parse_quote};

fn expand(
    args: TokenStream,
    input: TokenStream,
    f: fn(ImplItemFn) -> Result<Tokens>,
) -> TokenStream {
    if !args.is_empty() {
        return Error::new(proc_macro2::Span::call_site(), "unexpected options")
            .into_compile_error()
            .into();
    }
    syn::parse(input)
        .and_then(f)
        .unwrap_or_else(Error::into_compile_error)
        .into()
}

pub(super) fn may_unwind(args: TokenStream, input: TokenStream) -> TokenStream {
    if !args.is_empty() {
        return Error::new(
            proc_macro2::Span::call_site(),
            "may_unwind takes no arguments",
        )
        .into_compile_error()
        .into();
    }
    syn::parse(input)
        .map(|mut f: syn::ItemFn| {
            f.block.stmts.insert(
                0,
                parse_quote! {
                    #[allow(dead_code)]
                    const __ALAYA_MAY_UNWIND: () = ();
                },
            );
            quote!(#f)
        })
        .unwrap_or_else(Error::into_compile_error)
        .into()
}

/// Keep the selected types visible to rustc without modifying a generic
/// signature or adding executable code to a destructor.
pub(super) fn specialize(args: TokenStream, input: TokenStream) -> TokenStream {
    use syn::parse::Parser;
    use syn::punctuated::Punctuated;
    let parser = Punctuated::<syn::TypeParam, syn::Token![,]>::parse_terminated;
    parser
        .parse(args)
        .and_then(|params| {
            let mut f: syn::ItemFn = syn::parse(input)?;
            if params.is_empty() {
                return Err(Error::new_spanned(
                    f.sig,
                    "expected at least one type argument",
                ));
            }
            for param in params {
                let Some(ty) = &param.default else {
                    return Err(Error::new_spanned(param, "expected T = type"));
                };
                if !param.attrs.is_empty() || !param.bounds.is_empty() {
                    return Err(Error::new_spanned(param, "expected T = type"));
                }
                let name = quote::format_ident!("__AlayaSpecialize_{}", param.ident);
                if f.block.stmts.iter().any(|s| {
                    matches!(s,
                    Stmt::Item(syn::Item::Type(alias)) if alias.ident == name)
                }) {
                    return Err(Error::new_spanned(
                        param,
                        "duplicate or conflicting specialization",
                    ));
                }
                f.block.stmts.insert(
                    0,
                    parse_quote! {
                        #[allow(non_camel_case_types, dead_code)]
                        type #name = #ty;
                    },
                );
            }
            Ok(quote!(#f))
        })
        .unwrap_or_else(Error::into_compile_error)
        .into()
}

/// Describe a value visible in contracts. No projection is callable at runtime.
pub(super) fn model(args: TokenStream, input: TokenStream) -> TokenStream {
    let tokens = Tokens::from(input.clone());
    if let Ok(item @ (syn::Item::Trait(_) | syn::Item::Impl(_))) = syn::parse2(tokens.clone()) {
        if !args.is_empty() {
            return Error::new(proc_macro2::Span::call_site(), "unexpected model options")
                .into_compile_error()
                .into();
        }
        let body = match tokens.into_iter().last() {
            Some(proc_macro2::TokenTree::Group(g)) => Some(g),
            _ => None,
        };
        return specification::expand(item, body.as_ref())
            .unwrap_or_else(Error::into_compile_error)
            .into();
    }
    expand(args, input, projection)
}

/// Describe the additional resource needed to access a non-structural value.
pub(super) fn predicate(args: TokenStream, input: TokenStream) -> TokenStream {
    expand(args, input, ownership)
}

fn binding(p: &Pat) -> Result<&Ident> {
    if let Pat::Ident(b) = p
        && b.attrs.is_empty()
        && b.by_ref.is_none()
        && b.mutability.is_none()
        && b.subpat.is_none()
    {
        return Ok(&b.ident);
    }
    Err(Error::new_spanned(p, "expected an immutable binding"))
}

fn expression(f: &ImplItemFn) -> Result<&Expr> {
    if f.attrs.is_empty()
        && matches!(f.vis, syn::Visibility::Inherited)
        && f.defaultness.is_none()
        && let [Stmt::Expr(body, None)] = f.block.stmts.as_slice()
    {
        return Ok(body);
    }
    Err(Error::new_spanned(f, "expected a single ghost expression"))
}

fn cases(e: &syn::ExprMatch) -> Result<Tokens> {
    if !e.attrs.is_empty() || *e.expr != parse_quote!(self) || e.arms.is_empty() {
        return Err(Error::new_spanned(
            e,
            "match on self and give a model for each variant",
        ));
    }
    let mut rows = Vec::new();
    let mut patterns = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for arm in &e.arms {
        let (Pat::TupleStruct(left), Expr::Call(right)) = (&arm.pat, &*arm.body) else {
            return Err(Error::new_spanned(arm, "expected a pair of constructors"));
        };
        let Expr::Path(path) = &*right.func else {
            return Err(Error::new_spanned(right, "expected a model constructor"));
        };
        let c = &left.path.segments.last().unwrap().ident;
        let l = &path.path.segments.last().unwrap().ident;
        if !arm.attrs.is_empty()
            || arm.guard.is_some()
            || !left.attrs.is_empty()
            || left.qself.is_some()
            || !right.attrs.is_empty()
            || left.path != parse_quote!(Self::#c)
            || *right.func != parse_quote!(Self::Value::#l)
            || !seen.insert(c)
        {
            return Err(Error::new_spanned(
                arm,
                "expected one unguarded model per constructor",
            ));
        }
        let fields = left.elems.len();
        if fields != right.args.len() {
            return Err(Error::new_spanned(arm, "every field needs a model"));
        }
        for (field, arg) in left.elems.iter().zip(&right.args) {
            let x = binding(field)?;
            if *arg != parse_quote!(#x.model()) {
                return Err(Error::new_spanned(arg, "model each field once, in order"));
            }
        }
        // Keep a type-checked match in a discarded closure. rustc checks the
        // actual constructors, their arity, field types, and exhaustive coverage.
        let pat = &arm.pat;
        let names = left.elems.iter();
        patterns.push(quote!(#pat => { #(require_model(&#names);)* }));
        rows.push(quote!(::alaya::spec::Case {
            concrete: stringify!(#c), logical: stringify!(#l), fields: #fields
        }));
    }
    Ok(quote!({
        fn require_model<T: ::alaya::spec::Model>(_: &T) {}
        let _ = |value: Self| match value { #(#patterns),* };
        ::alaya::spec::Projection::Cases { rows: &[#(#rows),*] }
    }))
}

// Destructure the actual type without `..`. Rust checks both that the
// selected field is the only field and that its mathematical sort agrees.
fn newtype(call: &syn::ExprMethodCall) -> Result<Tokens> {
    let invalid = || Error::new_spanned(call, "expected self.0.model() or self.field.model()");
    let Expr::Field(field) = &*call.receiver else {
        return Err(invalid());
    };
    if *field.base != parse_quote!(self)
        || call.method != "model"
        || !call.args.is_empty()
        || call.turbofish.is_some()
        || !call.attrs.is_empty()
        || !field.attrs.is_empty()
    {
        return Err(invalid());
    }
    let pat = match &field.member {
        syn::Member::Unnamed(i) if i.index == 0 => quote!(Self(inner)),
        syn::Member::Named(name) => quote!(Self { #name: inner }),
        _ => return Err(invalid()),
    };
    Ok(quote!({
        fn require_model<T: ::alaya::spec::Model<Value = V>, V: ::alaya::spec::math::Sort>(_: &T) {}
        let _ = |value: &Self| {
            let #pat = value;
            require_model::<_, Self::Value>(inner);
        };
        ::alaya::spec::Projection::Newtype
    }))
}

fn projection(f: ImplItemFn) -> Result<Tokens> {
    if f.sig != parse_quote!(fn model(self) -> Self::Value) {
        return Err(Error::new_spanned(
            f.sig,
            "expected fn model(self) -> Self::Value",
        ));
    }
    let body = expression(&f)?;
    let view = if *body == parse_quote!(int(self)) {
        quote!(::alaya::spec::Projection::Integer)
    } else if *body == parse_quote!(nat(self)) {
        quote!(::alaya::spec::Projection::Natural)
    } else if *body == parse_quote!((*self).model()) {
        quote!(::alaya::spec::Projection::Deref)
    } else if *body == parse_quote!((self.0.model(), self.1.model())) {
        quote!(::alaya::spec::Projection::Product)
    } else if *body == parse_quote!(loan(self)) {
        quote!(::alaya::spec::Projection::Loan)
    } else if let Expr::MethodCall(call) = body {
        newtype(call)?
    } else if let Expr::Match(m) = body {
        cases(m)?
    } else {
        return Err(Error::new_spanned(body, "unsupported model projection"));
    };
    Ok(quote!(const VIEW: ::alaya::spec::Projection = #view;))
}

fn ownership(f: ImplItemFn) -> Result<Tokens> {
    let Some(FnArg::Typed(value)) = f.sig.inputs.last() else {
        return Err(Error::new_spanned(&f.sig, "missing model parameter"));
    };
    let m = binding(&value.pat)?;
    if f.sig != parse_quote!(fn own(self, #m: Self::Value)) {
        return Err(Error::new_spanned(
            f.sig,
            "expected fn own(self, value: Self::Value)",
        ));
    }
    let body = expression(&f)?;
    let pred = if *body == parse_quote!((*self).own(#m)) {
        quote!(Boxed)
    } else if *body == parse_quote!(exclusive(self, #m.entry, #m.on_release)) {
        quote!(Exclusive)
    } else {
        return Err(Error::new_spanned(body, "unsupported ownership relation"));
    };
    Ok(quote!(const OWN: ::alaya::spec::Ownership = ::alaya::spec::Ownership::#pred;))
}

#[cfg(test)]
#[path = "../../tests/unit/models.rs"]
mod tests;
