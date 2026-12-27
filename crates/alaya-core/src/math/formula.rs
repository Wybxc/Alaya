//! The same implication syntax in proof types and specification attributes.
//! Rust parses the surrounding macro. Within the formula we reuse syn's
//! precedence, grouping, closures, generic arguments and source positions.
use proc_macro2::{Group, TokenStream, TokenTree};
use quote::ToTokens;
use syn::{
    BinOp, Expr, Result, Token,
    parse::{ParseStream, Parser},
    spanned::Spanned,
    visit_mut::{self, VisitMut},
};

syn::custom_punctuation!(Implies, ==>);

// Borrow the right-associative, lowest-precedence slot in syn's expression
// grammar. Reserve it first so a real shift assignment can never be read as
// a proposition. The marker is eliminated before resolution or rustc.
fn mark(input: ParseStream<'_>) -> Result<TokenStream> {
    let mut out = TokenStream::new();
    while !input.is_empty() {
        // A nested macro owns its own token grammar. In particular, a
        // Rust macro expanding to a boolean must receive the original tokens.
        if input.peek(syn::Ident)
            && input.peek2(Token![!])
            && (input.peek3(syn::token::Paren)
                || input.peek3(syn::token::Brace)
                || input.peek3(syn::token::Bracket))
        {
            let path: syn::Ident = input.parse()?;
            let bang: Token![!] = input.parse()?;
            path.to_tokens(&mut out);
            bang.to_tokens(&mut out);
            out.extend([input.parse::<TokenTree>()?]);
            continue;
        }
        if input.peek(Implies) {
            let arrow: Implies = input.parse()?;
            Token![>>=](arrow.spans).to_tokens(&mut out);
        } else if input.peek(Token![>>=]) {
            return Err(input.error("shift assignment is not a logical connective"));
        } else {
            let mut t: TokenTree = input.parse()?;
            if let TokenTree::Group(group) = &mut t {
                let mut inner = Group::new(group.delimiter(), mark.parse2(group.stream())?);
                inner.set_span(group.span());
                *group = inner;
            }
            out.extend([t]);
        }
    }
    Ok(out)
}

enum Output {
    Logical,
    Boolean,
}

impl VisitMut for Output {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        if let Expr::Binary(b) = e
            && let BinOp::ShrAssign(arrow) = b.op
        {
            let (left, right) = (&b.left, &b.right);
            let attrs = &b.attrs;
            *e = match self {
                Self::Logical => {
                    syn::parse_quote_spanned!(arrow.span()=> #(#attrs)* symbol!("Imp")(#left, #right))
                }
                Self::Boolean => {
                    syn::parse_quote_spanned!(arrow.span()=> #(#attrs)* (!(#left) || (#right)))
                }
            };
        }
    }
}

fn read(input: ParseStream<'_>, mut output: Output) -> Result<Expr> {
    let mut e = syn::parse2(mark(input)?)?;
    output.visit_expr_mut(&mut e);
    Ok(e)
}

/// Read the body of a proposition macro or a mathematical trait clause.
pub fn proposition(input: ParseStream<'_>) -> Result<Expr> {
    read(input, Output::Logical)
}

/// A free-function clause goes through Rust's boolean type checker.
pub fn predicate(input: ParseStream<'_>) -> Result<Expr> {
    read(input, Output::Boolean)
}

/// The first operand of an assertion or a local proof block. Stop at the
/// outer comma, preserving any commas in groups and explicit type arguments.
#[cfg(feature = "language")]
pub(crate) fn claim(input: ParseStream<'_>) -> Result<Expr> {
    let mut tokens = TokenStream::new();
    while !input.is_empty() && !input.peek(Token![,]) {
        if input.peek(Token![::]) && input.peek3(Token![<]) {
            input
                .parse::<syn::AngleBracketedGenericArguments>()?
                .to_tokens(&mut tokens);
        } else {
            tokens.extend([input.parse::<TokenTree>()?]);
        }
    }
    proposition.parse2(tokens)
}
