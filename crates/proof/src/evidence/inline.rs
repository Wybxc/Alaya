//! A structured proof in an evidence position is a local contract.
//! Abstract over the path of proof binders and lift earlier premises
//! across later values. The parent specializes and applies that proof.
use super::Parameter;
use crate::{
    Hint, Law, Subproof,
    calls::Context,
    logic::{Scope, error, site, unannotated},
    lower::message,
};
use alaya::{Result, Term, Ty};
use syn::{Block, Expr, Macro, Token};

struct BlockProof {
    goal: Expr,
    body: Block,
}

impl syn::parse::Parse for BlockProof {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let goal = input.parse()?;
        input.parse::<Token![,]>()?;
        Ok(Self {
            goal,
            body: input.parse()?,
        })
    }
}

pub(super) fn lower<'a>(
    ctx: &Context<'a>,
    values: &Scope<'a>,
    path: &[(String, Parameter)],
    m: &Macro,
) -> Result<Subproof> {
    let BlockProof { goal, body } = m.parse_body().map_err(message)?;
    unannotated(&goal)?;
    let mut child = ctx.clone();
    child.scope = values.clone();
    let (result, ensures) = if matches!(goal, Expr::Closure(_)) {
        let (Ty::Arrow(a, b), Term::Lam(t, post)) = values.value(&goal, None)? else {
            return Err(error(&goal, "expected a typed logical return predicate"));
        };
        if *b != Ty::Prop || *a != t {
            return Err(error(&goal, "return predicate must have type A -> Prop"));
        }
        (Some(t), *post)
    } else {
        (None, values.prop(&goal)?)
    };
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
    let at = site(m);
    let id = format!("§block_{}_{}", at.0, at.1);
    let law = Law {
        id: id.clone(),
        params: values.params.len(),
        args,
        requires,
        result: result.clone(),
        ensures,
        decreases: None,
    };
    child.current = id;
    child.result = result;
    let code = child.block(&body, &Hint::default())?;
    Ok(Subproof(at, law, Box::new(code)))
}
