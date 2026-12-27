//! Capture declarations and modules for the catalog-aware Alaya front end.
#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::quote;
use syn::{ItemFn, Result};

/// Declare a mathematical definition. The function becomes a descriptor factory.
#[proc_macro_attribute]
pub fn logic(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand(attr, item, false)
}

/// Describe the proposition requested by a certificate consumer.
#[proc_macro_attribute]
pub fn goal(attr: TokenStream, item: TokenStream) -> TokenStream {
    expand(attr, item, true)
}

fn expand(attr: TokenStream, item: TokenStream, is_theorem: bool) -> TokenStream {
    match syn::parse::<ItemFn>(item).and_then(|f| declaration(attr.into(), f, is_theorem)) {
        Ok(tokens) => tokens.into(),
        Err(e) => e.into_compile_error().into(),
    }
}

fn declaration(attr: Tokens, mut f: ItemFn, theorem: bool) -> Result<Tokens> {
    let name = &f.sig.ident;
    let mut id = None;
    let mut catalog = None;
    let mut definitions = None;
    let parser = syn::meta::parser(|meta| {
        if meta.path.is_ident("id") && id.is_none() {
            id = Some(meta.value()?.parse::<syn::LitStr>()?);
        } else if meta.path.is_ident("catalog") && catalog.is_none() {
            catalog = Some(meta.value()?.parse::<syn::Path>()?);
        } else if meta.path.is_ident("definitions") && definitions.is_none() {
            let args;
            syn::parenthesized!(args in meta.input);
            definitions = Some(args.parse_terminated(syn::Path::parse_mod_style, syn::Token![,])?);
        } else {
            return Err(meta.error("expected a single id, catalog or definitions list"));
        }
        Ok(())
    });
    syn::parse::Parser::parse2(parser, attr)?;
    let catalog = catalog.unwrap_or_else(|| syn::parse_quote!(::alaya::Catalog::standard));
    let id = id.unwrap_or_else(|| syn::LitStr::new(&name.to_string(), name.span()));
    let definitions = definitions.unwrap_or_default();
    let definitions = definitions.iter();
    let vis = &f.vis;
    let attrs = std::mem::take(&mut f.attrs);
    let (ty, method) = if theorem {
        (quote!(::alaya::Theorem), quote!(goal))
    } else {
        (quote!(::alaya::Definition), quote!(definition))
    };
    // The catalog is only available when the descriptor is requested.
    // Parse the entire original signature and expression with the same
    // resolver used by proof modules, including custom definitions.
    let input = quote!(#f).to_string();
    Ok(quote! {
        #(#attrs)*
        #vis fn #name() -> ::alaya::Result<#ty> {
            let mut __alaya_db = #catalog();
            #(__alaya_db.declare(&#definitions()?)?;)*
            ::alaya::math::Profile::new(__alaya_db).#method(#id, #input)
        }
    })
}

/// Capture a complete proof book. Parsing and checking use the original file.
#[proc_macro_attribute]
pub fn module(args: TokenStream, input: TokenStream) -> TokenStream {
    use syn::{ItemMod, parse_macro_input};
    let item = parse_macro_input!(input as ItemMod);
    let name = item.ident;
    let vis = item.vis;
    if item.content.is_none() || !args.is_empty() {
        return syn::Error::new_spanned(name, "expected an inline proof module without options")
            .into_compile_error()
            .into();
    }
    let Some(source) = proc_macro::Span::call_site()
        .local_file()
        .and_then(|p| p.canonicalize().ok())
        .and_then(|p| p.to_str().map(str::to_owned))
    else {
        return syn::Error::new_spanned(name, "proof modules need a UTF-8 source file")
            .into_compile_error()
            .into();
    };
    quote! {
        #vis mod #name {
            pub const BOOK: ::alaya::language::Source = ::alaya::language::Source {
                text: include_str!(#source), module: stringify!(#name), file: file!()
            };
        }
    }
    .into()
}
