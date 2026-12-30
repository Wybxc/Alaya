//! Bind an application to identities, including across renamed imports.
//! Only scalar observations, slice roots and names cross this boundary.
use super::{Check, Scope, Script, Sort, expect, local};
use alaya_elab::language::inline::predicate::{Annotation, Application, Kind};
use svr_ir::annotation::{Argument, Assertion, Member};
use syn::Expr;

fn argument(site: &Scope<'_, '_>, e: &Expr) -> Check<Argument> {
    match e {
        Expr::Path(x)
            if x.attrs.is_empty()
                && x.qself.is_none()
                && let Some(id) = x.path.get_ident() =>
        {
            if id == "result" {
                return Ok(Argument::Result);
            }
            if !site.marker.bindings.contains_key(&id.to_string()) {
                return Ok(Argument::Ghost(id.to_string()));
            }
        }
        Expr::Call(c)
            if c.attrs.is_empty()
                && c.args.len() == 1
                && matches!(&*c.func, Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident("cells")) =>
        {
            return Ok(Argument::Cells(local(site, &c.args[0])?.0));
        }
        Expr::MethodCall(c)
            if c.attrs.is_empty()
                && c.turbofish.is_none()
                && c.method == "len"
                && c.args.is_empty() =>
        {
            return Ok(Argument::Length(local(site, &c.receiver)?.0));
        }
        _ => {}
    }
    Ok(Argument::Value(expect(site, e, Sort::Int)?))
}

pub(super) fn bind(
    site: &Scope<'_, '_>,
    script: &Script,
    p: Annotation,
) -> Check<(Assertion, Vec<Member>)> {
    if script.target.is_some() || p.members().count() != script.libraries.len() {
        return Err("expected resolved Alaya proof modules for all predicates and rules".into());
    }
    for name in &p.binders {
        if site.marker.bindings.contains_key(name) {
            return Err(format!("ghost `{name}` shadows a visible Rust binding"));
        }
    }
    let mut modules = script.libraries.iter();
    let mut bind = |f: Application| -> Check<svr_ir::annotation::Application> {
        let args = f
            .arguments
            .iter()
            .map(|e| argument(site, e))
            .collect::<Check<_>>()?;
        let owner = modules.next().ok_or("missing predicate owner")?;
        Ok(((owner.clone(), f.member.name.to_string()), args))
    };
    let assertion = bind(p.assertion)?;
    let value = match p.kind {
        Kind::Contract(post) => Assertion::Contract(p.binders, assertion, bind(post)?),
        Kind::Invariant(rank) => Assertion::Invariant(p.binders, assertion, bind(rank)?),
        Kind::Checkpoint => Assertion::Checkpoint(assertion),
    };
    let rules = modules
        .zip(p.rules)
        .map(|(m, r)| (m.clone(), r.name.to_string()))
        .collect();
    Ok((value, rules))
}
