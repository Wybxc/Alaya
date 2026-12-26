//! Stage a proof file as host input. No proof search or proof checking happens here.
#![forbid(unsafe_code)]
use proc_macro::TokenStream;
use quote::quote;
use syn::{ItemMod, parse_macro_input};

#[proc_macro_attribute]
pub fn module(args: TokenStream, input: TokenStream) -> TokenStream {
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
            pub const BOOK: ::svr_proof::Source = ::svr_proof::Source {
                text: include_str!(#source), module: stringify!(#name), file: file!()
            };
        }
    }
    .into()
}
