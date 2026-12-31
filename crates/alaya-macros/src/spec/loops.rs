//! Attach the proof to the test, including the false (zero-trip) edge.
//! An enclosing contract and a direct statement attribute share this pass.
use proc_macro::TokenStream;
use proc_macro2::{Span, TokenStream as Tokens};
use quote::{quote, quote_spanned};
use syn::visit_mut::{self, VisitMut};
use syn::{Attribute, Block, Error, Expr, Ident, Result, Stmt, parse_quote, spanned::Spanned};

fn annotation(attr: &Attribute, general: bool) -> Option<&Ident> {
    let path = attr.path();
    let mut parts = path.segments.iter().rev();
    let name = &parts.next()?.ident;
    if (name == "invariant" || name == "decreases" || (general && name == "using"))
        && (path.is_ident(name)
            || (parts.next().is_some_and(|p| p.ident == "alaya") && parts.next().is_none()))
    {
        Some(name)
    } else {
        None
    }
}

// Qualified applications and ghost binders refer to the proof library.
// All other loop clauses use the ordinary place and formula elaborator.
fn uses_library(attr: &Attribute) -> bool {
    #[cfg(feature = "language")]
    if let Ok(e) = attr.parse_args::<Expr>() {
        return matches!(e, Expr::Closure(_))
            || alaya_elab::language::inline::predicate::Application::new(e).is_ok();
    }
    let _ = attr;
    false
}

fn instrument(e: &mut Expr, general: bool) -> Result<()> {
    let attrs = match e {
        Expr::While(w) => &mut w.attrs,
        Expr::Loop(l) => &mut l.attrs,
        Expr::ForLoop(f) if f.attrs.iter().any(|a| annotation(a, general).is_some()) => {
            return Err(Error::new_spanned(
                f.for_token,
                "loop specifications currently require `while` or `loop`",
            ));
        }
        _ => return Ok(()),
    };
    let mut steps = Tokens::new();
    let mut location = None;
    let mut assertion = None;
    let mut rank = None;
    let mut rules = Vec::new();
    for a in std::mem::take(attrs) {
        if let Some(name) = annotation(&a, general) {
            let args = &a.meta.require_list()?.tokens;
            location.get_or_insert(a.span());
            if !general || (name != "using" && !uses_library(&a)) {
                steps.extend(quote!(#name!(#args);));
            } else if name == "using" {
                rules.push(args.clone());
            } else {
                let slot = if name == "invariant" {
                    &mut assertion
                } else {
                    &mut rank
                };
                if slot.replace(args.clone()).is_some() {
                    return Err(Error::new_spanned(a, "duplicate spatial loop clause"));
                }
            }
        } else {
            attrs.push(a);
        }
    }
    let Some(span) = location else { return Ok(()) };
    if general {
        let inv = assertion.ok_or_else(|| Error::new(span, "a spatial loop needs an invariant"))?;
        let rank = rank.unwrap_or_else(|| quote!(_));
        steps = quote!(induct!(#inv, #rank #(, #rules)*); #steps);
    }
    let marker: Stmt = syn::parse2(quote_spanned!(span=> ::alaya::proof! { #steps }))?;
    match e {
        Expr::While(w) => {
            let cond = &w.cond;
            if let Expr::Let(test) = &**cond {
                // Keep the scrutinee in place. Wrapping it in a block
                // would move its value before a by-reference pattern.
                let (attrs, label, body) = (&w.attrs, &w.label, &w.body);
                let (pat, expr) = (&test.pat, &test.expr);
                *e = parse_quote! {
                    #(#attrs)* #label loop {
                        #marker
                        match #expr {
                            #pat => #body,
                            _ => break,
                        }
                    }
                };
            } else {
                w.cond = parse_quote!({ #marker #cond });
            }
        }
        Expr::Loop(l) => l.body.stmts.insert(0, marker),
        _ => unreachable!(),
    }
    Ok(())
}

struct Loops(Result<()>, bool);

impl VisitMut for Loops {
    fn visit_item_mut(&mut self, _: &mut syn::Item) {} // Nested owners bind their own proof sites.

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        if self.0.is_ok() {
            visit_mut::visit_expr_mut(self, e);
        }
        if self.0.is_ok() {
            self.0 = instrument(e, self.1);
        }
    }
}

pub(super) fn expand(body: &mut Block) -> Result<()> {
    let mut pass = Loops(Ok(()), false);
    pass.visit_block_mut(body);
    pass.0
}

#[cfg(feature = "language")]
pub(super) fn expand_assertions(body: &mut Block) -> Result<()> {
    let mut pass = Loops(Ok(()), true);
    pass.visit_block_mut(body);
    pass.0
}

pub(crate) fn attribute(kind: &str, args: TokenStream, item: TokenStream) -> TokenStream {
    let name = Ident::new(kind, Span::call_site());
    let args = Tokens::from(args);
    let item = Tokens::from(item);
    syn::parse2::<Block>(quote!({ #[#name(#args)] #item }))
        .and_then(|mut block| {
            if !matches!(
                block.stmts.as_slice(),
                [Stmt::Expr(Expr::While(_) | Expr::Loop(_), _)]
            ) {
                return Err(Error::new_spanned(block, "expected a `while` or `loop`"));
            }
            expand(&mut block)?;
            let stmts = block.stmts;
            Ok(quote!(#(#stmts)*))
        })
        .unwrap_or_else(Error::into_compile_error)
        .into()
}
