//! Mathematical methods resolve against the receiver's sort. Explicit
//! applications and method calls share the same type substitution.
use super::{Expr, Result, Scope, Ty, Vars, constant, error, typed};
use syn::{ExprCall, ExprMethodCall, GenericArgument};

pub(crate) fn bind_types(pattern: &Ty, ty: &Ty, values: &mut [Option<Ty>]) -> Result<()> {
    match (pattern, ty) {
        (Ty::Param(i), _) => {
            let entry = values.get_mut(*i).ok_or("invalid polymorphic argument")?;
            if entry.is_none() {
                *entry = Some(ty.clone())
            }
            if entry.as_ref() == Some(ty) {
                return Ok(());
            }
        }
        (Ty::Prop, Ty::Prop) => return Ok(()),
        (Ty::Con(f, xs), Ty::Con(g, ys)) if f == g && xs.len() == ys.len() => {
            return xs
                .iter()
                .zip(ys)
                .try_for_each(|(x, y)| bind_types(x, y, values));
        }
        (Ty::Arrow(a, b), Ty::Arrow(x, y)) => {
            bind_types(a, x, values)?;
            return bind_types(b, y, values);
        }
        _ => {}
    }
    Err(format!("incompatible argument {ty:?} for {pattern:?}"))
}

impl Scope<'_> {
    /// Only an unapplied catalog constant introduces fresh type slots.
    /// A variable's type parameters already belong to the enclosing law.
    pub(super) fn call_hint(&self, c: &ExprCall, vars: &Vars) -> Option<Ty> {
        let mut t = self.hint(&c.func, vars)?;
        let mut slots = match &*c.func {
            syn::Expr::Path(p)
                if !vars.iter().any(|(n, ..)| p.path.is_ident(n))
                    && self.type_args(&p.path).ok()?.is_empty() =>
            {
                let id = self.constant_id(&p.path).ok()?;
                let signature = self.profile.catalog.constants.iter().find(|v| v.id == id)?;
                vec![None; signature.params]
            }
            _ => vec![],
        };
        for arg in &c.args {
            let Ty::Arrow(dom, cod) = t else { return None };
            if !slots.is_empty()
                && let Some(ty) = self.hint(arg, vars)
                && bind_types(&dom, &ty, &mut slots).is_err()
            {
                slots.clear();
            }
            t = *cod;
        }
        if !slots.is_empty()
            && let Some(types) = slots.into_iter().collect::<Option<Vec<_>>>()
        {
            return t.instantiate(&types).ok();
        }
        Some(t)
    }

    /// A method is precisely Sort.method(receiver, ...). Unrelated names
    /// and proof rules never participate in mathematical method lookup.
    pub(super) fn method(&self, m: &ExprMethodCall, vars: &Vars) -> Result<(Expr, Ty)> {
        let receiver = self
            .hint(&m.receiver, vars)
            .ok_or_else(|| error(&m.receiver, "expected a known mathematical receiver sort"))?;
        let Ty::Con(owner, _) = &receiver else {
            return Err(error(
                &m.receiver,
                "qualify the method on an unknown receiver sort",
            ));
        };
        let id = format!("{owner}.{}", m.method);
        let signature = self
            .profile
            .catalog
            .constants
            .iter()
            .find(|c| c.id == id)
            .ok_or_else(|| error(&m.method, format!("no mathematical method {id}")))?;
        let Ty::Arrow(first, tail) = &signature.ty else {
            return Err(error(&m.method, format!("{id} has no receiver")));
        };
        if !matches!(first.as_ref(), Ty::Con(sort, _) if sort == owner) {
            return Err(error(
                &m.method,
                format!("{id} must take {owner} as its first argument"),
            ));
        }
        if let Some(arguments) = &m.turbofish {
            if arguments.args.len() != signature.params {
                return Err(error(arguments, "wrong number of method type arguments"));
            }
            let types = arguments
                .args
                .iter()
                .map(|arg| match arg {
                    GenericArgument::Type(t) => self.ty(t),
                    other => Err(error(other, "expected a type argument")),
                })
                .collect::<Result<Vec<_>>>()?;
            let result = tail.instantiate(&types)?;
            return Ok((typed(id, types), result));
        }
        // The receiver can itself be an inferred polymorphic application.
        // Its type is only a hint for subsequent operators and lambdas.
        // Leave the actual substitution to the ordinary term elaborator.
        let mut slots = vec![None; signature.params];
        let hint = bind_types(first, &receiver, &mut slots)
            .ok()
            .and_then(|()| slots.into_iter().collect::<Option<Vec<_>>>())
            .and_then(|types| tail.instantiate(&types).ok())
            .unwrap_or_else(|| *tail.clone());
        Ok((constant(id), hint))
    }
}
