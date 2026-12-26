//! Rust-shaped syntax is parsed at compile time. Expansions construct
//! untrusted data through the same elaborator as handwritten clients.
#![forbid(unsafe_code)]

mod math;
mod proof;

use math::Context;
use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::{quote, quote_spanned};
use syn::{
    Error, FnArg, GenericParam, Ident, ItemFn, Pat, Result, ReturnType, Stmt, Type,
    spanned::Spanned,
};

/// Declare a mathematical definition. The function becomes a descriptor factory.
#[proc_macro_attribute]
pub fn logic(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand(attr, item, false)
}

/// Declare a proposition or a structured proof with an explicit postcondition.
#[proc_macro_attribute]
pub fn theorem(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand(attr, item, true)
}

fn expand(attr: TokenStream, item: TokenStream, is_theorem: bool) -> TokenStream {
    match syn::parse::<ItemFn>(item).and_then(|f| declaration(attr.into(), f, is_theorem)) {
        Ok(tokens) => tokens.into(),
        Err(e) => e.into_compile_error().into(),
    }
}

fn variable(p: &Pat) -> Result<Ident> {
    if let Pat::Ident(x) = p
        && x.by_ref.is_none()
        && x.mutability.is_none()
        && x.subpat.is_none()
        && !x.ident.to_string().starts_with("__alaya")
    {
        return Ok(x.ident.clone());
    }
    Err(Error::new_spanned(
        p,
        "expected an immutable mathematical variable",
    ))
}

fn declaration(attr: Tokens, f: ItemFn, theorem: bool) -> Result<Tokens> {
    let sig = &f.sig;
    let name = &sig.ident;
    if sig.constness.is_some()
        || sig.asyncness.is_some()
        || sig.unsafety.is_some()
        || sig.abi.is_some()
        || sig.generics.where_clause.is_some()
        || sig.variadic.is_some()
    {
        return Err(Error::new_spanned(
            sig,
            "expected a pure mathematical signature with unconstrained type parameters",
        ));
    }
    let mut id = name.to_string();
    let mut catalog = quote!(::alaya::Catalog::standard);
    use syn::parse::Parser;
    let options =
        syn::punctuated::Punctuated::<syn::MetaNameValue, syn::Token![,]>::parse_terminated
            .parse2(attr)?;
    let mut custom = false;
    for meta in options {
        if meta.path.is_ident("id")
            && let syn::Expr::Lit(x) = &meta.value
            && let syn::Lit::Str(s) = &x.lit
        {
            id = s.value();
        } else if meta.path.is_ident("catalog")
            && let syn::Expr::Path(path) = &meta.value
        {
            catalog = quote!(#path);
            custom = true;
        } else {
            return Err(Error::new_spanned(
                meta,
                "expected id = \"stable.name\" or catalog = my_catalog",
            ));
        }
    }
    let mut env = Context::new(name.clone());
    env.custom = custom;
    for param in &sig.generics.params {
        let GenericParam::Type(p) = param else {
            return Err(Error::new_spanned(
                param,
                "only type parameters are supported",
            ));
        };
        if !p.bounds.is_empty() || p.default.is_some() {
            return Err(Error::new_spanned(
                p,
                "expected an unbounded type parameter",
            ));
        }
        env.types.push(p.ident.clone());
    }
    let n = env.types.len();
    let mut bindings = vec![];
    let mut args = vec![];
    for arg in &sig.inputs {
        let FnArg::Typed(p) = arg else {
            return Err(Error::new_spanned(
                arg,
                "methods are not mathematical declarations",
            ));
        };
        let x = variable(&p.pat)?;
        if env.vars.contains_key(&x.to_string()) || x == "result" {
            return Err(Error::new_spanned(
                &x,
                "duplicate or reserved parameter name",
            ));
        }
        let ty = env.ty(&p.ty)?;
        env.insert(&x, math::hint_ty(&p.ty));
        bindings.push(quote_spanned! {p.span()=> let #x = __alaya_decl.bind(stringify!(#x),#ty);});
        args.push(x);
    }

    let mut attrs = vec![];
    let mut pre = vec![];
    let mut post = vec![];
    for a in &f.attrs {
        if a.path().is_ident("ensures") || a.path().is_ident("requires") {
            if !theorem {
                return Err(Error::new_spanned(
                    a,
                    "logical definitions have a body, not a contract",
                ));
            }
            let e = env.parse(a.meta.require_list()?.tokens.clone())?;
            if a.path().is_ident("ensures") {
                post.push(e);
            } else {
                pre.push(e);
            }
        } else {
            attrs.push(a);
        }
    }
    let result = match &sig.output {
        ReturnType::Default => None,
        ReturnType::Type(_, a) => Some(a.as_ref()),
    };
    let (ty, body) = if post.is_empty() {
        if !pre.is_empty() {
            return Err(Error::new_spanned(
                sig,
                "a proof with requires needs an ensures clause",
            ));
        }
        let Some(result) = result else {
            return Err(Error::new_spanned(
                sig,
                "give the mathematical result type or an ensures clause",
            ));
        };
        let [Stmt::Expr(body, None)] = &f.block.stmts[..] else {
            return Err(Error::new_spanned(
                &f.block,
                "expected one mathematical expression without a trailing semicolon",
            ));
        };
        let expr = env.expr(body, math::hint_ty(result))?;
        if theorem {
            if !matches!(result,Type::Path(p) if p.path.is_ident("Prop")) {
                return Err(Error::new_spanned(
                    result,
                    "a theorem statement must return Prop",
                ));
            }
            (
                quote!(::alaya::Theorem),
                quote!(__alaya_decl.theorem(&__alaya_db,#expr)),
            )
        } else {
            let ret = env.ty(result)?;
            (
                quote!(::alaya::Definition),
                quote!(__alaya_decl.define(&__alaya_db,#ret,#expr)),
            )
        }
    } else {
        let code = proof::program(&env, &args, &pre, &post, result, &f.block)?;
        (quote!(::alaya::ProofProgram), code)
    };
    let vis = &f.vis;
    Ok(quote! {
        #(#attrs)*
        #[allow(unused_variables)]
        #vis fn #name()->::alaya::Result<#ty> {
            let __alaya_db=#catalog();
            let mut __alaya_decl=::alaya::Declaration::new(#id,#n);
            #(#bindings)*
            #body
        }
    })
}
