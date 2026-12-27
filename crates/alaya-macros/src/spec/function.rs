//! The Rust compiler typechecks each clause in the same lexical scope as
//! the executable. No string parser and no runtime call are needed.
use super::{Tokens, binding};
use alaya_core::math::formula::predicate;
use quote::quote;
use syn::{Error, FnArg, ItemFn, Result, ReturnType, parse_quote};

pub(super) fn expand(mut f: ItemFn) -> Result<Tokens> {
    let sig = &f.sig;
    let ReturnType::Type(_, result) = &sig.output else {
        return Err(Error::new_spanned(sig, "expected an explicit return type"));
    };
    if sig.constness.is_some()
        || sig.asyncness.is_some()
        || sig.unsafety.is_some()
        || sig.abi.is_some()
        || sig.variadic.is_some()
        || !sig.generics.params.is_empty()
        || sig.generics.where_clause.is_some()
    {
        return Err(Error::new_spanned(
            sig,
            "expected a safe monomorphic Rust function",
        ));
    }
    for param in &sig.inputs {
        let FnArg::Typed(arg) = param else {
            return Err(Error::new_spanned(param, "expected a free function"));
        };
        if !arg.attrs.is_empty() || binding(&arg.pat)? == "result" {
            return Err(Error::new_spanned(
                param,
                "expected a plain parameter other than `result`",
            ));
        }
    }
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    for attr in std::mem::take(&mut f.attrs) {
        if attr.path().is_ident("requires") {
            requires.push(attr.parse_args_with(predicate)?);
        } else if attr.path().is_ident("ensures") {
            ensures.push(attr.parse_args_with(predicate)?);
        } else {
            f.attrs.push(attr);
        }
    }
    if ensures.is_empty() {
        return Err(Error::new_spanned(
            sig,
            "a free function specification needs at least one #[ensures(...)]",
        ));
    }
    let (pre, post) = (requires.len(), ensures.len());
    let mut inputs = sig.inputs.clone();
    inputs.push(parse_quote!(result: #result));
    let clauses = syn::parse2(quote! {
        #[allow(dead_code, unused_variables, clippy::too_many_arguments)]
        fn __alaya_contract(#inputs) -> ::alaya::spec::Clauses<#pre, #post> {
            ::alaya::spec::Clauses {
                requires: [#(#requires),*],
                ensures: [#(#ensures),*],
            }
        }
    })?;
    f.block.stmts.insert(0, clauses);
    Ok(quote!(#f))
}
