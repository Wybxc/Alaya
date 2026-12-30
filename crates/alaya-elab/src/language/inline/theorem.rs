//! Abstract the values of one program point into the parameters of an
//! ordinary proof function. The host resolves the arguments independently.
//! The proof and its statement pass through the regular module elaborator.
use super::{Step, Syntax};
use crate::math::spatial;
use quote::{ToTokens, format_ident, quote};
use std::collections::BTreeMap;
use syn::{
    Error, Expr, Ident, Result, parse_quote,
    visit_mut::{self, VisitMut},
};

#[derive(Debug)]
pub struct Theorem {
    pub arguments: Vec<Expr>,
    pub premises: Vec<usize>,
    pub spatial: bool,
    parameters: Vec<syn::FnArg>,
    goal: Expr,
    evidence: Expr,
}

impl Theorem {
    pub fn declaration(&self, name: &str) -> String {
        let name = format_ident!("{name}");
        let Self {
            parameters,
            goal,
            evidence,
            ..
        } = self;
        quote!(pub fn #name(#(#parameters),*) -> proof!(#goal) { #evidence }).to_string()
    }
}

fn spelling(expr: &Expr) -> String {
    expr.to_token_stream().to_string()
}

fn referenced(tokens: proc_macro2::TokenStream, name: &str) -> bool {
    tokens.into_iter().any(|t| match t {
        proc_macro2::TokenTree::Group(g) => referenced(g.stream(), name),
        proc_macro2::TokenTree::Ident(i) => i == name,
        _ => false,
    })
}

/// A variable in the claim or in a named premise is an input to the
/// proof function. A projection or dereference is one input in its own
/// right. Only the host is allowed to resolve a place or to read it.
#[derive(Default)]
struct Observations {
    values: Vec<(Ident, Expr)>,
    collecting: bool,
}

impl VisitMut for Observations {
    fn visit_expr_mut(&mut self, expr: &mut Expr) {
        let simple = match expr {
            Expr::Path(p) if p.qself.is_none() => p.path.get_ident().cloned(),
            _ => None,
        };
        if simple.is_some()
            || matches!(
                expr,
                Expr::Field(_)
                    | Expr::Unary(syn::ExprUnary {
                        op: syn::UnOp::Deref(_),
                        ..
                    })
            )
        {
            let key = spelling(expr);
            let i = if let Some(i) = self.values.iter().position(|(_, x)| spelling(x) == key) {
                i
            } else if self.collecting {
                let i = self.values.len();
                let n = simple.unwrap_or_else(|| format_ident!("__observation_{i}"));
                self.values.push((n, expr.clone()));
                i
            } else {
                return;
            };
            if self.collecting {
                let index = i as u64;
                *expr = parse_quote!(__read(#index));
            } else {
                let name = &self.values[i].0;
                *expr = parse_quote!(#name);
            }
            return;
        }
        visit_mut::visit_expr_mut(self, expr)
    }

    fn visit_type_macro_mut(&mut self, t: &mut syn::TypeMacro) {
        if t.mac.path.is_ident("proof")
            && let Ok(mut formula) = t.mac.parse_body_with(crate::math::formula::proposition)
        {
            self.visit_expr_mut(&mut formula);
            t.mac.tokens = formula.into_token_stream();
        }
    }
}

fn mathematical(
    mut goal: Expr,
    mut body: Expr,
    facts: &BTreeMap<String, usize>,
    prior: &[Step],
) -> Result<Theorem> {
    let mut obs = Observations {
        collecting: true,
        ..Default::default()
    };
    obs.visit_expr_mut(&mut goal);
    let mut requirements = vec![];
    let mut premises = vec![];
    for (name, &i) in facts {
        if !referenced(body.to_token_stream(), name) {
            continue;
        }
        let mut premise = prior[i]
            .claim
            .clone()
            .ok_or_else(|| Error::new_spanned(&body, "missing premise"))?;
        if spatial::read(&premise)?.is_some() {
            return Err(Error::new_spanned(
                &body,
                "a spatial occurrence cannot be used as evidence",
            ));
        }
        obs.visit_expr_mut(&mut premise);
        let id: Ident = syn::parse_str(name)?;
        requirements.push(parse_quote!(#id: proof!(#premise)));
        premises.push(i);
    }
    obs.collecting = false;
    obs.visit_expr_mut(&mut body);
    // Quantify over a snapshot. All projections of a given place share
    // the same slot, even when the proof uses it in several subterms.
    let mut parameters: Vec<syn::FnArg> = vec![parse_quote!(__read: fn(Nat) -> Int)];
    let lets = obs.values.iter().enumerate().map(|(i, (n, _))| {
        let slot = i as u64;
        quote!(let #n = __read(#slot);)
    });
    let body: Expr = parse_quote!({ #(#lets)* #body });
    parameters.extend(requirements);
    Ok(Theorem {
        arguments: obs.values.into_iter().map(|(_, x)| x).collect(),
        premises,
        spatial: false,
        parameters,
        goal,
        evidence: body,
    })
}

fn product(args: &[Expr]) -> Expr {
    let Some((last, more)) = args.split_last() else {
        return parse_quote!(emp());
    };
    more.iter()
        .rev()
        .fold(last.clone(), |r, l| parse_quote!(sep(#l,#r)))
}

/// Reconstruct the goal from named opaque inputs and BI connectives.
/// The host rechecks the instantiated judgment against its *actual* view.
fn conclusion(args: &[(Ident, Expr)], goal: &Expr) -> Result<Expr> {
    if let Some((n, _)) = args.iter().find(|(_, x)| spelling(x) == spelling(goal)) {
        return Ok(parse_quote!(#n));
    }
    if let Expr::Call(c) = goal
        && let Expr::Path(op) = &*c.func
    {
        if op.path.is_ident("emp") && c.args.is_empty() {
            return Ok(goal.clone());
        }
        if op.path.is_ident("sep") || op.path.is_ident("either") {
            let xs = c
                .args
                .iter()
                .map(|a| conclusion(args, a))
                .collect::<Result<Vec<_>>>()?;
            if op.path.is_ident("sep") {
                return Ok(product(&xs));
            }
            if let [p, q] = xs.as_slice() {
                return Ok(parse_quote!(either(#p,#q)));
            }
        }
    }
    Err(Error::new_spanned(
        goal,
        "the spatial conclusion needs an assertion supplied by from(...)",
    ))
}

fn spatial(goal: &Expr, inputs: &Expr, body: &Expr) -> Result<Theorem> {
    let mut values = vec![];
    let bindings = match inputs {
        Expr::Tuple(t) => t.elems.iter().collect::<Vec<_>>(),
        other => vec![other],
    };
    if bindings.is_empty() {
        return Err(Error::new_spanned(
            inputs,
            "expected a nonempty spatial input",
        ));
    }
    for (i, binding) in bindings.into_iter().enumerate() {
        let (name, value) = if let Expr::Assign(a) = binding {
            let Expr::Path(p) = &*a.left else {
                return Err(Error::new_spanned(a, "expected an assertion name"));
            };
            (p.path.require_ident()?.clone(), a.right.as_ref())
        } else {
            (format_ident!("__input_{i}"), binding)
        };
        spatial::assertion(value)?;
        values.push((name, value.clone()));
    }
    let pre = product(
        &values
            .iter()
            .map(|(n, _)| parse_quote!(#n))
            .collect::<Vec<_>>(),
    );
    let post = conclusion(&values, goal)?;
    let parameters = values
        .iter()
        .map(|(n, _)| parse_quote!(#n: IProp))
        .collect();
    Ok(Theorem {
        arguments: values.into_iter().map(|(_, x)| x).collect(),
        premises: vec![],
        spatial: true,
        parameters,
        goal: parse_quote!(entails(#pre, #post)),
        evidence: body.clone(),
    })
}

pub(super) fn local(
    row: &Syntax,
    facts: &BTreeMap<String, usize>,
    prior: &[Step],
) -> Result<Option<Theorem>> {
    let Some(goal) = &row.claim else {
        return Ok(None);
    };
    fn direct(e: &Expr) -> &Expr {
        match e {
            Expr::Block(b)
                if b.label.is_none()
                    && let [syn::Stmt::Expr(inner, _)] = b.block.stmts.as_slice() =>
            {
                direct(inner)
            }
            Expr::Paren(x) => direct(&x.expr),
            _ => e,
        }
    }
    let e = direct(&row.evidence);
    if matches!(e, Expr::Path(_) | Expr::Infer(_))
        || matches!(e, Expr::Call(c) if super::automatic(c))
    {
        return Ok(None);
    }
    if spatial::read(goal)?.is_some() {
        if let Expr::Call(c) = e
            && matches!(&*c.func, Expr::Path(p) if p.qself.is_none() && p.path.is_ident("from"))
        {
            let [args, body] = c.args.iter().collect::<Vec<_>>()[..] else {
                return Err(Error::new_spanned(c, "expected from(inputs, evidence)"));
            };
            return spatial(goal, args, body).map(Some);
        }
        return Ok(None);
    }
    // A theorem application on a stated mathematical goal always has
    // the ordinary meaning, including implicit arguments and subproofs.
    mathematical(goal.clone(), row.evidence.clone(), facts, prior).map(Some)
}
