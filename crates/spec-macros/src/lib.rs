//! Verification-only projections, ownership, and trait specifications.
#![forbid(unsafe_code)]

mod specification;

#[proc_macro_attribute]
pub fn spec(args: TokenStream, input: TokenStream) -> TokenStream {
    if !args.is_empty() {
        return Error::new(proc_macro2::Span::call_site(), "unexpected spec options")
            .into_compile_error()
            .into();
    }
    syn::parse(input)
        .and_then(specification::expand)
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

/// Describe a value visible in contracts. No projection is callable at runtime.
#[proc_macro_attribute]
pub fn model(args: TokenStream, input: TokenStream) -> TokenStream {
    expand(args, input, projection)
}

/// Describe the additional resource needed to access a non-structural value.
#[proc_macro_attribute]
pub fn predicate(args: TokenStream, input: TokenStream) -> TokenStream {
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
        rows.push(quote!(::svr_spec::Case {
            concrete: stringify!(#c), logical: stringify!(#l), fields: #fields
        }));
    }
    Ok(quote!({
        fn require_model<T: ::svr_spec::Model>(_: &T) {}
        let _ = |value: Self| match value { #(#patterns),* };
        ::svr_spec::Projection::Cases { rows: &[#(#rows),*] }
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
        quote!(::svr_spec::Projection::Signed)
    } else if *body == parse_quote!(nat(self)) {
        quote!(::svr_spec::Projection::Natural)
    } else if *body == parse_quote!((*self).model()) {
        quote!(::svr_spec::Projection::Deref)
    } else if *body == parse_quote!((self.0.model(), self.1.model())) {
        quote!(::svr_spec::Projection::Product)
    } else if *body == parse_quote!(loan(self)) {
        quote!(::svr_spec::Projection::Loan)
    } else if let Expr::Match(m) = body {
        cases(m)?
    } else {
        return Err(Error::new_spanned(body, "unsupported model projection"));
    };
    Ok(quote!(const VIEW: ::svr_spec::Projection = #view;))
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
    Ok(quote!(const OWN: ::svr_spec::Ownership = ::svr_spec::Ownership::#pred;))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structural_models_cannot_drop_duplicate_or_swap_fields() {
        for body in ["a.model()", "a.model(), a.model()", "b.model(), a.model()"] {
            let text = format!("match self {{ Self::Add(a,b) => Self::Value::Add({body}) }}");
            assert!(cases(&syn::parse_str(&text).unwrap()).is_err(), "{body}");
        }
    }
}
