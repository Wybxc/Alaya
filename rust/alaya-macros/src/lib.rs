//! Capture declarations and modules for the catalog-aware Alaya front end.
#![forbid(unsafe_code)]

use proc_macro::TokenStream;
use proc_macro2::TokenStream as Tokens;
use quote::quote;
use syn::{
    Attribute, Ident, Result, Token, Visibility,
    parse::{ParseStream, Parser},
};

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
    match (|input: ParseStream| declaration(attr.into(), input, is_theorem)).parse(item) {
        Ok(tokens) => tokens.into(),
        Err(e) => e.into_compile_error().into(),
    }
}

fn declaration(attr: Tokens, input: ParseStream, theorem: bool) -> Result<Tokens> {
    // Capture the header only. Mathematical binders and the body are
    // parsed together once the requested catalog is available.
    let attrs = input.call(Attribute::parse_outer)?;
    let vis: Visibility = input.parse()?;
    let _: Token![fn] = input.parse()?;
    let name: Ident = input.parse()?;
    let tail: Tokens = input.parse()?;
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
    let (ty, method) = if theorem {
        (quote!(::alaya::Theorem), quote!(goal))
    } else {
        (quote!(::alaya::Definition), quote!(definition))
    };
    let input = quote!(fn #name #tail).to_string();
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
    // The shared reader checks the original file, including the module
    // marker. Avoid building another syntax tree for every proof here.
    let header = |input: ParseStream| -> Result<_> {
        let vis: Visibility = input.parse()?;
        let _: Token![mod] = input.parse()?;
        let name: Ident = input.parse()?;
        let group: proc_macro2::Group = input.parse()?;
        Ok((vis, name, group.delimiter()))
    };
    let (vis, name, delimiter) = syn::parse_macro_input!(input with header);
    if delimiter != proc_macro2::Delimiter::Brace || !args.is_empty() {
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
