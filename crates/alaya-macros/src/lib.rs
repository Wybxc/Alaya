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

fn definition_list(meta: &syn::meta::ParseNestedMeta<'_>) -> Result<Vec<syn::Path>> {
    let args;
    syn::parenthesized!(args in meta.input);
    Ok(args
        .parse_terminated(syn::Path::parse_mod_style, syn::Token![,])?
        .into_iter()
        .collect())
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
            definitions = Some(definition_list(&meta)?);
        } else {
            return Err(meta.error("expected a single id, catalog or definitions list"));
        }
        Ok(())
    });
    syn::parse::Parser::parse2(parser, attr)?;
    let origin = if catalog.is_some() {
        "custom"
    } else {
        "standard"
    };
    let catalog = catalog.unwrap_or_else(|| syn::parse_quote!(::alaya::Catalog::standard));
    let id = id.unwrap_or_else(|| syn::LitStr::new(&name.to_string(), name.span()));
    let definitions = definitions.unwrap_or_default();
    let (ty, method) = if theorem {
        (quote!(::alaya::Theorem), quote!(goal))
    } else {
        (quote!(::alaya::Definition), quote!(definition))
    };
    let input = quote!(fn #name #tail).to_string();
    Ok(quote! {
        #(#attrs)*
        #vis fn #name() -> ::alaya::Result<#ty> {
            const __ALAYA_MATH: ::alaya::math::Source = ::alaya::math::Source {
                id: #id, kind: stringify!(#method), file: file!(), text: #input,
                catalog: #origin, definitions: &[#(#definitions),*]
            };
            __ALAYA_MATH.profile(#catalog())?.#method(__ALAYA_MATH.id, __ALAYA_MATH.text)
        }
    })
}

/// Capture one proof module. Rust can put it alongside ordinary items,
/// other proof modules and conditionally compiled implementations.
#[proc_macro_attribute]
pub fn module(args: TokenStream, input: TokenStream) -> TokenStream {
    let mut definitions = None;
    let options = syn::meta::parser(|meta| {
        if !meta.path.is_ident("definitions") || definitions.is_some() {
            return Err(meta.error("expected a single definitions list"));
        }
        definitions = Some(definition_list(&meta)?);
        Ok(())
    });
    syn::parse_macro_input!(args with options);
    // The descriptor lives one module below the attribute. Resolve explicit
    // relative paths in the author's scope, even if that scope shadows a name.
    let mut definitions = definitions.unwrap_or_default();
    for path in &mut definitions {
        let first = &mut path.segments[0].ident;
        if first == "self" {
            *first = Ident::new("super", first.span());
        } else if first == "super" {
            *path = syn::parse_quote!(super::#path);
        }
    }
    let header = |input: ParseStream| -> Result<_> {
        let attrs = input.call(Attribute::parse_outer)?;
        let vis: Visibility = input.parse()?;
        let _: Token![mod] = input.parse()?;
        let name: Ident = input.parse()?;
        let group: proc_macro2::Group = input.parse()?;
        Ok((attrs, vis, name, group))
    };
    let (attrs, vis, name, group) = syn::parse_macro_input!(input with header);
    if group.delimiter() != proc_macro2::Delimiter::Brace {
        return syn::Error::new_spanned(name, "expected an inline proof module")
            .into_compile_error()
            .into();
    }
    let source = module_source(&vis, &name, &group);
    let scope =
        (!definitions.is_empty()).then(|| quote! { #[allow(unused_imports)] use super::*; });
    quote! {
        #(#attrs)*
        #vis mod #name {
            #scope
            pub const BOOK: ::alaya::language::Source = ::alaya::language::Source {
                text: #source, module: stringify!(#name), file: file!(),
                definitions: &[#(#definitions),*]
            };
        }
    }
    .into()
}

fn module_source(vis: &Visibility, name: &Ident, group: &proc_macro2::Group) -> String {
    // Preserve positions in the authored body. A macro expansion can supply
    // spans from its definition or call site. Use a snippet only when it
    // tokenizes to the actual body supplied by rustc.
    let tokens = group.stream().to_string();
    let body = group
        .span()
        .source_text()
        .filter(|s| {
            s.strip_prefix('{')
                .and_then(|s| s.strip_suffix('}'))
                .and_then(|s| s.parse::<Tokens>().ok())
                .is_some_and(|stream| stream.to_string() == tokens)
        })
        .unwrap_or_else(|| format!("{{ {tokens} }}"));
    let start = group.span_open().unwrap();
    let mut text = String::from("#[alaya::module]");
    for _ in 1..start.line() {
        text.push('\n');
    }
    if !matches!(vis, Visibility::Inherited) {
        text.push_str(&quote!(#vis).to_string());
        text.push(' ');
    }
    text.push_str(&format!("mod {name}"));
    let before = text.rsplit('\n').next().unwrap().chars().count() + 1;
    text.extend(std::iter::repeat_n(
        ' ',
        start.column().saturating_sub(before),
    ));
    text.push_str(&body);
    text.push('\n');
    text
}

#[cfg(feature = "spec")]
mod spec;

/// Declare a type's mathematical projection.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn model(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::model(args, item)
}

/// Describe the ownership predicate for a model.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn predicate(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::predicate(args, item)
}

/// Bind ghost arguments for a pair of user-defined Alaya predicates.
#[cfg(all(feature = "spec", feature = "language"))]
#[proc_macro_attribute]
pub fn spatial(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::clause("spatial", args, item)
}

/// Permit an unwind exit after checking its cleanup and postcondition.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn may_unwind(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::may_unwind(args, item)
}

/// Check a generic body at a stated scalar instantiation. The Rust item
/// remains generic and every verified caller must use the same arguments.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn specialize(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::specialize(args, item)
}

/// Require termination in addition to safety and correctness on return.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn total(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::clause("total", args, item)
}

/// Require a condition on the original arguments of a Rust function.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn requires(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::clause("requires", args, item)
}

/// Check a postcondition on the arguments and the returned `result`.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn ensures(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::clause("ensures", args, item)
}

/// Apply a checked Alaya theorem to a function’s verification conditions.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn using(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::clause("using", args, item)
}

/// Attach an assertion to the test of a `while` or the head of a `loop`.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn invariant(args: TokenStream, item: TokenStream) -> TokenStream {
    spec::loops::attribute("invariant", args, item)
}

/// Give the mathematical measure for a loop or a recursive function.
/// Every reachable back edge or call within the recursive group must
/// strictly decrease the declared measure.
#[cfg(feature = "spec")]
#[proc_macro_attribute]
pub fn decreases(args: TokenStream, item: TokenStream) -> TokenStream {
    if syn::parse::<syn::ItemFn>(item.clone()).is_ok() {
        spec::clause("decreases", args, item)
    } else {
        spec::loops::attribute("decreases", args, item)
    }
}

/// Attach a verification script to this exact MIR location. The script
/// is data, so it cannot capture, borrow or evaluate a Rust expression.
/// The only executable binding is a zero-sized unit.
#[proc_macro]
pub fn proof(input: TokenStream) -> TokenStream {
    let script = input.to_string();
    // Resolve item identities without evaluating any proof operand.
    // A spatial lemma may live in a renamed module in a dependency.
    let tokens = Tokens::from(input);
    let target = syn::parse2::<syn::Block>(quote!({#tokens}))
        .ok()
        .and_then(|block| {
            block.stmts.into_iter().find_map(|s| {
                let syn::Stmt::Local(l) = s else { return None };
                let syn::Expr::Call(c) = *l.init?.expr else {
                    return None;
                };
                if !matches!(&*c.func,syn::Expr::Path(p) if p.path.is_ident("apply_spec")) {
                    return None;
                }
                let syn::Expr::Path(path) = c.args.first()? else {
                    return None;
                };
                if !path.attrs.is_empty()
                    || path.qself.is_some()
                    || path.path.segments.iter().any(|s| !s.arguments.is_empty())
                {
                    return None;
                }
                Some(quote! { let _ = #path; })
            })
        });
    let bindings = target.unwrap_or_default();
    #[cfg(feature = "language")]
    let mut bindings = bindings;
    #[cfg(feature = "language")]
    if let Ok(Some(spec)) = alaya_elab::language::inline::predicate::annotation(&script) {
        for member in spec.members() {
            let path = &member.module;
            bindings.extend(quote! { let _ = &#path::BOOK; });
        }
    } else if let Ok(steps) = alaya_elab::language::inline::parse(&script) {
        for step in steps {
            if let alaya_elab::language::inline::Evidence::Checkpoint(cut) = &step.evidence {
                for member in cut.members() {
                    let path = &member.module;
                    bindings.extend(quote! { let _ = &#path::BOOK; });
                }
            } else if let Some((owner, _)) = step.spatial_rule()
                && let Ok(path) = syn::parse_str::<syn::Path>(&owner.replace('.', "::"))
            {
                bindings.extend(quote! { let _ = &#path::BOOK; });
            }
        }
    }
    let captured = if bindings.is_empty() {
        quote!(#script)
    } else {
        quote!({ #bindings #script })
    };
    quote! {{
        const __ALAYA_PROOF: () = {
            const __ALAYA_SCRIPT: &str = #captured;
        };
        let __alaya_site = __ALAYA_PROOF;
    }}
    .into()
}
