//! Give typed ghost clauses the scalar types declared by the operation.
//! This only types the uncalled contract helper. Extraction independently
//! checks the actual FnMut dispatch and argument types using rustc.
use std::collections::BTreeMap;
use syn::visit_mut::{self, VisitMut};
use syn::{
    Error, Generics, Ident, PathArguments, Result, ReturnType, Type, TypeBareFn, TypeParamBound,
    WherePredicate,
};

#[derive(Default)]
pub(super) struct Views(BTreeMap<Ident, Type>);

fn variable(ty: &Type) -> Option<&Ident> {
    if let Type::Path(p) = ty
        && p.qself.is_none()
    {
        p.path.get_ident()
    } else {
        None
    }
}

impl Views {
    pub fn infer(&mut self, generics: &Generics, receiver: &Type, sig: &TypeBareFn) -> Result<()> {
        let Type::Reference(r) = receiver else {
            return Ok(());
        };
        let Some(name) = variable(&r.elem) else {
            return Ok(());
        };
        let params = generics
            .type_params()
            .filter(|p| p.ident == *name)
            .flat_map(|p| &p.bounds);
        let predicates = generics
            .where_clause
            .iter()
            .flat_map(|w| &w.predicates)
            .filter_map(|p| match p {
                WherePredicate::Type(p) if variable(&p.bounded_ty) == Some(name) => Some(&p.bounds),
                _ => None,
            })
            .flatten();
        let mut bind = |arg: &Type, ty: &Type| -> Result<()> {
            if let Some(id) = variable(arg)
                && generics.type_params().any(|p| &p.ident == id)
                && self
                    .0
                    .insert(id.clone(), ty.clone())
                    .is_some_and(|old| &old != ty)
            {
                return Err(Error::new_spanned(
                    ty,
                    "inconsistent operation type parameters",
                ));
            }
            Ok(())
        };
        for bound in params.chain(predicates) {
            if let TypeParamBound::Trait(t) = bound
                && let Some(last) = t.path.segments.last()
                && last.ident == "FnMut"
                && let PathArguments::Parenthesized(a) = &last.arguments
            {
                if a.inputs.len() + 1 != sig.inputs.len() {
                    return Err(Error::new_spanned(
                        sig,
                        "operation input count differs from FnMut",
                    ));
                }
                for (arg, ty) in a.inputs.iter().zip(sig.inputs.iter().skip(1)) {
                    bind(arg, &ty.ty)?;
                }
                if let (ReturnType::Type(_, arg), ReturnType::Type(_, ty)) =
                    (&a.output, &sig.output)
                {
                    bind(arg, ty)?;
                }
            }
        }
        Ok(())
    }
}

impl VisitMut for Views {
    fn visit_type_mut(&mut self, ty: &mut Type) {
        if let Some(t) = variable(ty).and_then(|id| self.0.get(id)) {
            *ty = t.clone();
        } else {
            visit_mut::visit_type_mut(self, ty)
        }
    }
}
