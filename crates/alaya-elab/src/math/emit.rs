//! Generate constructors for the checked syntax tree. Emitted code needs
//! only the core data structures and never reparses the source expression.
use crate::{Definition, Term, Transparency, Ty};
use proc_macro2::TokenStream;
use quote::quote;
use syn::Path;

fn ty(root: &Path, t: &Ty) -> TokenStream {
    match t {
        Ty::Param(i) => quote!(#root::Ty::Param(#i)),
        Ty::Prop => quote!(#root::Ty::Prop),
        Ty::Con(id, args) => {
            let args = args.iter().map(|a| ty(root, a));
            quote!(#root::Ty::Con(#id.into(), ::std::vec![#(#args),*]))
        }
        Ty::Arrow(dom, cod) => {
            let dom = ty(root, dom);
            let cod = ty(root, cod);
            quote!((#dom).arrow(#cod))
        }
    }
}

fn term(root: &Path, t: &Term) -> TokenStream {
    match t {
        Term::Var(i) => quote!(#root::Term::Var(#i)),
        Term::Const(id, args) => {
            let args = args.iter().map(|a| ty(root, a));
            quote!(#root::Term::Const(#id.into(), ::std::vec![#(#args),*]))
        }
        Term::App(f, x) => {
            let f = term(root, f);
            let x = term(root, x);
            quote!((#f).app(#x))
        }
        Term::Lam(a, body) => {
            let a = ty(root, a);
            let body = term(root, body);
            quote!(#root::Term::lam(#a, #body))
        }
    }
}

/// Emit a Rust expression constructing `definition`. Set `root` to the
/// downstream path of the Alaya crate or its re-export. This carries no
/// evidence that a definition has the intended meaning.
pub fn quote_definition(root: &Path, definition: &Definition) -> TokenStream {
    let Definition {
        id,
        params,
        args,
        result,
        body,
        transparency,
    } = definition;
    let args = args.iter().map(|a| ty(root, a));
    let result = ty(root, result);
    let body = term(root, body);
    let transparency = match transparency {
        Transparency::Transparent => quote!(#root::Transparency::Transparent),
        Transparency::Opaque => quote!(#root::Transparency::Opaque),
    };
    quote!(#root::Definition {
        id: #id.into(),
        params: #params,
        args: ::std::vec![#(#args),*],
        result: #result,
        body: #body,
        transparency: #transparency,
    })
}
