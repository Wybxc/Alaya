//! A structured proof in an evidence position is a local contract.
//! Abstract over the path of proof binders and lift earlier premises
//! across later values. The parent specializes and applies that proof.
use super::Parameter;
use crate::language::{
    Code, Hint, Law, Site, Subproof,
    calls::Context,
    logic::{Scope, error, site, unannotated},
    lower::message,
};
use crate::{Result, Term, Ty};
use syn::{Block, Expr, Macro, Token};

struct BlockProof {
    goal: Expr,
    body: Block,
}

impl syn::parse::Parse for BlockProof {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let goal = crate::math::formula::claim(input)?;
        input.parse::<Token![,]>()?;
        Ok(Self {
            goal,
            body: input.parse()?,
        })
    }
}

fn contract(values: &Scope<'_>, goal: Expr) -> Result<(Option<Ty>, Term)> {
    unannotated(&goal)?;
    Ok(if matches!(goal, Expr::Closure(_)) {
        let (Ty::Arrow(a, b), Term::Lam(t, post)) = values.value(&goal, None)? else {
            return Err(error(&goal, "expected a typed logical return predicate"));
        };
        if *b != Ty::Prop || *a != t {
            return Err(error(&goal, "return predicate must have type A -> Prop"));
        }
        (Some(t), *post)
    } else {
        (None, values.prop(&goal)?)
    })
}

pub(super) fn proposition(values: &Scope<'_>, m: &Macro) -> Result<Term> {
    let BlockProof { goal, .. } = m.parse_body().map_err(message)?;
    let (result, post) = contract(values, goal)?;
    Ok(match result {
        Some(a) => Term::exists(a, post),
        None => post,
    })
}

pub(super) fn lower<'a>(
    ctx: &Context<'a>,
    values: &Scope<'a>,
    path: &[(String, Parameter)],
    m: &Macro,
) -> Result<Subproof> {
    let BlockProof { goal, body } = m.parse_body().map_err(message)?;
    let (result, ensures) = contract(values, goal)?;
    abstracted(ctx, values, path, site(m), (result, ensures), |child| {
        child.block(&body, &Hint::default())
    })
}

/// A targeted block returns its local theorem. A calculation can
/// additionally synthesize its interface from the annotated rows.
pub(super) fn expression<'a>(
    ctx: &Context<'a>,
    values: &Scope<'a>,
    path: &[(String, Parameter)],
    expr: &Expr,
    expected: Option<&Term>,
) -> Result<Subproof> {
    let at = site(expr);
    if let Expr::Macro(m) = expr
        && m.mac.path.is_ident("calc")
    {
        let chain = super::calculation::Chain::read(values, &m.mac)?;
        let goal = expected.unwrap_or(&chain.goal).clone();
        return abstracted(ctx, values, path, at, (None, goal), |child| {
            chain.lower(child)
        });
    }
    let p = expected.ok_or_else(|| {
        error(
            expr,
            "a structured block needs a result type, annotate its binding",
        )
    })?;
    let output = match p.bind("Exists") {
        Ok((t, b)) => (Some(t.clone()), b.clone()),
        Err(_) => (None, p.clone()),
    };
    abstracted(ctx, values, path, at, output, |child| {
        child.result_expr(expr, &Hint::default()).map(Code::attach)
    })
}

pub(super) fn abstracted<'a>(
    ctx: &Context<'a>,
    values: &Scope<'a>,
    path: &[(String, Parameter)],
    at: Site,
    (result, ensures): (Option<Ty>, Term),
    lower: impl FnOnce(&Context<'a>) -> Result<Code>,
) -> Result<Subproof> {
    let mut child = ctx.clone();
    child.scope = values.clone();
    let mut args = vec![];
    let mut requires: Vec<(String, Term)> = vec![];
    for (name, param) in path {
        match param {
            Parameter::Arbitrary(ty) => {
                for (_, p) in &mut requires {
                    *p = p.shift(1)?;
                }
                args.push((name.clone(), ty.clone()));
            }
            Parameter::Assume(p) => {
                requires.push((name.clone(), p.clone()));
            }
        }
    }
    for (name, p) in &requires {
        child.note(name, p.clone())?;
    }
    let id = format!("§block_{}_{}", at.0, at.1);
    let law = Law {
        id,
        params: values.params.len(),
        args,
        requires,
        result,
        ensures,
        decreases: None,
    };
    child.begin(&law);
    let code = lower(&child)?;
    Ok(Subproof(at, law, Box::new(code)))
}
