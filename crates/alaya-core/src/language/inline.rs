//! Proof blocks embedded at an execution point. The host supplies the
//! meaning of visible terms and the final goal. No Rust MIR is needed here.
use crate::math::formula::claim;
use std::collections::BTreeMap;
use syn::{Expr, ExprCall, Pat, Stmt, Token, Type, parse::ParseStream};

/// A reference names an earlier step in the same block. The host gives
/// meaning to scalar terms, while proof binding and rule syntax stay here.
#[derive(Debug)]
pub enum Evidence {
    Auto,
    Hole,
    Exact(usize),
    Rule {
        name: String,
        args: Vec<Expr>,
        premises: Vec<Option<usize>>,
    },
}

#[derive(Debug)]
pub struct Step {
    pub claim: Option<Expr>,
    pub evidence: Evidence,
}

struct Syntax {
    name: Option<syn::Ident>,
    claim: Option<Expr>,
    evidence: Expr,
}

fn assertion(input: ParseStream<'_>) -> syn::Result<Syntax> {
    let prop = claim(input)?;
    input.parse::<Token![,]>()?;
    let evidence = input.parse()?;
    input.parse::<Option<Token![,]>>()?;
    Ok(Syntax {
        name: None,
        claim: Some(prop),
        evidence,
    })
}

fn automatic(c: &ExprCall) -> bool {
    c.attrs.is_empty()
        && c.args.is_empty()
        && matches!(c.func.as_ref(), Expr::Path(p) if p.path.is_ident("auto"))
}

fn evidence(e: &Expr, facts: &BTreeMap<String, usize>) -> syn::Result<Evidence> {
    match e {
        Expr::Block(b)
            if b.attrs.is_empty()
                && b.label.is_none()
                && let [Stmt::Expr(inner, _)] = b.block.stmts.as_slice() =>
        {
            evidence(inner, facts)
        }
        Expr::Paren(x) if x.attrs.is_empty() => evidence(&x.expr, facts),
        Expr::Infer(x) if x.attrs.is_empty() => Ok(Evidence::Hole),
        Expr::Call(c) if automatic(c) => Ok(Evidence::Auto),
        Expr::Call(c)
            if c.attrs.is_empty()
                && let Expr::Path(p) = c.func.as_ref()
                && p.qself.is_none()
                && p.path.leading_colon.is_none()
                && p.path.segments.len() >= 2
                && p.path.segments.iter().all(|s| s.arguments.is_empty()) =>
        {
            let name = p
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect::<Vec<_>>()
                .join(".");
            let mut args = Vec::new();
            let mut premises = Vec::new();
            for arg in &c.args {
                if let Expr::Call(call) = arg
                    && automatic(call)
                {
                    premises.push(None);
                } else if let Expr::Path(x) = arg
                    && let Some(id) = x.path.get_ident()
                    && let Some(&index) = facts.get(&id.to_string())
                {
                    premises.push(Some(index));
                } else {
                    if !premises.is_empty() {
                        return Err(syn::Error::new_spanned(
                            arg,
                            "terms must precede rule premises",
                        ));
                    }
                    args.push(arg.clone());
                }
            }
            Ok(Evidence::Rule {
                name,
                args,
                premises,
            })
        }
        Expr::Path(p)
            if p.attrs.is_empty()
                && let Some(id) = p.path.get_ident() =>
        {
            let index = facts
                .get(&id.to_string())
                .ok_or_else(|| syn::Error::new_spanned(id, format!("unknown proof `{id}`")))?;
            Ok(Evidence::Exact(*index))
        }
        _ => Err(syn::Error::new_spanned(
            e,
            "unsupported inline proof evidence",
        )),
    }
}

/// A single cut can use the short form `proof!(P, { ... })`. A block can
/// establish several facts and ends with evidence for the ambient goal.
pub fn parse(script: &str) -> syn::Result<Vec<Step>> {
    use syn::parse::Parser;
    if let Ok(step) = assertion.parse_str(script) {
        return Ok(vec![Step {
            claim: step.claim,
            evidence: evidence(&step.evidence, &BTreeMap::new())?,
        }]);
    }
    let block: syn::Block = syn::parse_str(&format!("{{{script}}}"))?;
    let mut steps = Vec::new();
    let mut facts = BTreeMap::new();
    for (i, stmt) in block.stmts.iter().enumerate() {
        let row = match stmt {
            Stmt::Local(l)
                if l.attrs.is_empty()
                    && let Pat::Type(t) = &l.pat
                    && let Pat::Ident(id) = t.pat.as_ref()
                    && id.by_ref.is_none()
                    && id.mutability.is_none()
                    && id.subpat.is_none()
                    && let Type::Macro(ty) = t.ty.as_ref()
                    && ty.mac.path.is_ident("proof")
                    && let Some(init) = &l.init
                    && init.diverge.is_none() =>
            {
                Syntax {
                    name: Some(id.ident.clone()),
                    claim: Some(ty.mac.parse_body_with(claim)?),
                    evidence: (*init.expr).clone(),
                }
            }
            Stmt::Macro(s) if s.attrs.is_empty() && s.mac.path.is_ident("assert") => {
                s.mac.parse_body_with(assertion)?
            }
            Stmt::Expr(e, _) if i + 1 == block.stmts.len() => Syntax {
                name: None,
                claim: None,
                evidence: e.clone(),
            },
            _ => {
                return Err(syn::Error::new_spanned(
                    stmt,
                    "expected a proof binding, assertion or final evidence",
                ));
            }
        };
        let method = evidence(&row.evidence, &facts)?;
        if let Some(id) = row.name
            && facts.insert(id.to_string(), i).is_some()
        {
            return Err(syn::Error::new_spanned(
                &id,
                format!("duplicate proof binding `{id}`"),
            ));
        }
        steps.push(Step {
            claim: row.claim,
            evidence: method,
        });
    }
    if steps.is_empty() {
        return Err(syn::Error::new(
            block.brace_token.span.open(),
            "empty proof block",
        ));
    }
    Ok(steps)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rule_uses_prior_proof_and_local_terms() {
        let steps = parse("let h: proof!(x < 10) = auto(); assert!(x+1 <= 10, Int::next_le_of_lt(x, 10, h)); auto()").unwrap();
        let Evidence::Rule {
            name,
            args,
            premises,
        } = &steps[1].evidence
        else {
            panic!("expected a rule")
        };
        assert_eq!(name, "Int.next_le_of_lt");
        assert_eq!(args.len(), 2);
        assert_eq!(premises, &[Some(0)]);
        assert!(steps[2].claim.is_none() && matches!(steps[2].evidence, Evidence::Auto));
    }

    #[test]
    fn scope_is_local_and_ordered() {
        for script in [
            "",
            "let h: proof!(true) = h; h",
            "let x = 7; x",
            "let h: proof!(true) = auto(); let h: proof!(true) = auto(); h",
            "Int::le_trans(auto(), 1)",
            "unsafe { auto() }",
        ] {
            assert!(parse(script).is_err(), "{script}");
        }
        assert!(matches!(parse("_").unwrap()[0].evidence, Evidence::Hole));
        assert!(matches!(
            parse("true, {auto()}").unwrap()[0].evidence,
            Evidence::Auto
        ));
    }
}
