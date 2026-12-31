//! Bind an application to identities, including across renamed imports.
//! Only scalar observations, slice roots and names cross this boundary.
use super::{Check, Scope, Script, Sort, expect, local};
use alaya_elab::language::inline::predicate::{self, Annotation, Application, Kind};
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
                && matches!(&*c.func, Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none()
                    && p.path.is_ident("final_value")) =>
        {
            return Ok(Argument::FinalValue(expect(site, &c.args[0], Sort::Int)?));
        }
        Expr::Call(c)
            if c.attrs.is_empty()
                && c.args.len() == 1
                && matches!(&*c.func, Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none()
                    && p.path.is_ident("buffer")) =>
        {
            let p = &c.args[0];
            let shape = if matches!(p, Expr::Path(p) if p.path.is_ident("result")) {
                &site.marker.result
            } else {
                local(site, p)?.1
            };
            let crate::layout::Shape::Data(ty) = shape else {
                return Err("buffer requires a raw pointer to an integer or boolean".into());
            };
            return Ok(Argument::Array(ty.clone()));
        }
        Expr::Call(c)
            if c.attrs.is_empty()
                && c.args.is_empty()
                && matches!(&*c.func, Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident("address_limit")) =>
        {
            return Ok(Argument::AddressLimit);
        }
        Expr::Call(c)
            if c.attrs.is_empty()
                && c.args.len() == 1
                && matches!(&*c.func, Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none()
                    && (p.path.is_ident("allocation") || p.path.is_ident("cells"))) =>
        {
            let ticket = matches!(&*c.func, Expr::Path(p) if p.path.is_ident("allocation"));
            let root = &c.args[0];
            if ticket || matches!(root, Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_))) {
                let p = match root {
                    Expr::Unary(u) if !ticket && matches!(u.op, syn::UnOp::Deref(_)) => &u.expr,
                    _ => root,
                };
                let shape = if matches!(p, Expr::Path(p) if p.path.is_ident("result")) {
                    &site.marker.result
                } else {
                    local(site, p)?.1
                };
                let crate::layout::Shape::Boxed {
                    payload: Some(ty), ..
                } = shape
                else {
                    return Err("expected a box with a known scalar layout".into());
                };
                return Ok(if ticket {
                    Argument::Allocation(ty.clone())
                } else {
                    Argument::Member(0, ty.clone())
                });
            }
            if let Expr::Field(f) = &c.args[0] {
                let (_, shape, _) = local(site, &f.base)?;
                if let crate::layout::Shape::Boxed { fields, .. } = shape {
                    let i = site.field(shape, &f.member)?;
                    let field = fields[i]
                        .as_ref()
                        .ok_or("box field requires a known scalar layout and offset")?;
                    return Ok(Argument::Member(field.offset, field.ty.clone()));
                }
            }
            let (place, shape, _) = local(site, root)?;
            if let crate::layout::Shape::Data(ty) = shape {
                return Ok(Argument::Buffer(ty.clone()));
            }
            return Ok(Argument::Cells(place));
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

type Libraries<'a> = std::slice::Iter<'a, String>;

fn application(
    site: &Scope<'_, '_>,
    modules: &mut Libraries<'_>,
    f: Application,
) -> Check<svr_ir::annotation::Application> {
    let args = f
        .arguments
        .iter()
        .map(|e| argument(site, e))
        .collect::<Check<_>>()?;
    let owner = modules.next().ok_or("missing predicate owner")?;
    Ok(((owner.clone(), f.member.name.to_string()), args))
}

fn rules(modules: &mut Libraries<'_>, names: Vec<predicate::Member>) -> Check<Vec<Member>> {
    names
        .into_iter()
        .map(|r| {
            let owner = modules.next().ok_or("missing rule owner")?;
            Ok((owner.clone(), r.name.to_string()))
        })
        .collect()
}

pub(super) fn checkpoint(
    site: &Scope<'_, '_>,
    modules: &mut Libraries<'_>,
    cut: predicate::Checkpoint,
) -> Check<svr_ir::annotation::Explicit> {
    Ok(svr_ir::annotation::Explicit::Checkpoint(
        application(site, modules, cut.assertion)?,
        rules(modules, cut.rules)?,
    ))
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
    let assertion = application(site, &mut modules, p.assertion)?;
    let value = match p.kind {
        Kind::Contract(post) => {
            Assertion::Contract(p.binders, assertion, application(site, &mut modules, post)?)
        }
        Kind::Invariant(rank) => Assertion::Invariant(
            p.binders,
            assertion,
            rank.map(|r| application(site, &mut modules, r))
                .transpose()?,
        ),
    };
    Ok((value, rules(&mut modules, p.rules)?))
}
