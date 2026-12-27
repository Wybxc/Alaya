//! Resolve method syntax before ordinary application inference.
use super::super::calculation::relation;
use super::{Context, Frame, error};
use crate::Result;
use std::borrow::Cow;
use syn::Expr;

impl Context<'_> {
    /// Use the actual receiver in this lexical frame. A method has the
    /// same argument order and the same permissions as the expanded call.
    pub(super) fn expand<'e>(&self, frame: &Frame<'_>, e: &'e Expr) -> Result<Cow<'e, Expr>> {
        let Expr::MethodCall(m) = e else {
            return self.forward(e);
        };
        // A let binding may also contain a mathematical method. Its
        // receiver is resolved by the shared term elaborator.
        if !matches!(
            m.method.to_string().as_str(),
            "symm" | "trans" | "congr" | "rewrite"
        ) {
            return Ok(Cow::Borrowed(e));
        }
        if !m.attrs.is_empty() || m.turbofish.is_some() {
            return Err(error(m, "unexpected proof method modifiers"));
        }
        if m.method == "rewrite" {
            // Receiver and destination are needed together at check time.
            return Ok(Cow::Borrowed(e));
        }
        Ok(Cow::Owned(self.method(frame, m)?))
    }

    // Expand each operand before inspecting its relation. Probing the
    // unexpanded receiver here and again during ordinary type inference
    // would duplicate all work at every link in a long method chain.
    fn method(&self, frame: &Frame<'_>, m: &syn::ExprMethodCall) -> Result<Expr> {
        let expand = |x: &Expr| self.expand(frame, x).map(Cow::into_owned);
        let receiver = expand(&m.receiver)?;
        let mut args = m
            .args
            .iter()
            .map(expand)
            .collect::<Result<syn::punctuated::Punctuated<_, syn::Token![,]>>>()?;
        let method = &m.method;
        let target: syn::Path = match (method.to_string().as_str(), m.args.len()) {
            ("symm", 0) | ("congr", 1) => syn::parse_quote_spanned!(method.span()=> Eq::#method),
            ("trans", 1) => {
                let head = |x: &Expr| -> Result<String> {
                    self.synthesize(frame, x)?
                        .as_ref()
                        .and_then(relation)
                        .map(|(id, ..)| id.to_owned())
                        .ok_or_else(|| error(x, "trans needs an identified binary relation"))
                };
                let left = head(&receiver)?;
                if left == "Eq" {
                    // Equality transitivity is a certificate instruction. It
                    // remains available without a registered Eq.trans lemma.
                    syn::parse_quote_spanned!(method.span()=> Eq::trans)
                } else {
                    let right = head(&args[0])?;
                    let mut applicable = frame
                        .values
                        .profile
                        .composition
                        .iter()
                        .filter(|j| j.left == left && j.right == right);
                    let Some(join) = applicable.next() else {
                        return Err(error(
                            m,
                            format!("no registered composition for {left} then {right}"),
                        ));
                    };
                    if applicable.next().is_some() {
                        return Err(error(
                            m,
                            format!("ambiguous composition for {left} then {right}"),
                        ));
                    }
                    let mut p: syn::Path = syn::parse_str(&join.rule.replace('.', "::"))
                        .map_err(|_| error(m, "registered composition has no Rust path"))?;
                    for segment in &mut p.segments {
                        segment.ident.set_span(method.span());
                    }
                    if self.rule_id(&p)?.as_deref() != Some(join.rule.as_str()) {
                        return Err(error(m, "unknown composition rule"));
                    }
                    p
                }
            }
            _ => {
                return Err(error(
                    m,
                    "expected .symm(), .trans(rhs), .congr(arg) or .rewrite(equality)",
                ));
            }
        };
        args.insert(0, receiver);
        Ok(Expr::Call(syn::ExprCall {
            attrs: vec![],
            func: Box::new(syn::parse_quote_spanned!(method.span()=> #target)),
            paren_token: m.paren_token,
            args,
        }))
    }
}
