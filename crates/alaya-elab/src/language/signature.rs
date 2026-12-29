//! Dependent notation at the boundary of a staged proof module. The
//! output is still an ordinary Law over Alaya values and propositions.
use crate::language::logic::{Scope, error, unannotated_type};
use crate::{Result, Term, Ty};
use syn::{Expr, ReturnType, Type, TypeBareFn};

#[derive(Clone, Debug)]
pub(crate) enum EvidenceType {
    Proof(Term),
    Package(Ty, Term),
}

impl EvidenceType {
    pub fn proposition(self) -> Term {
        match self {
            Self::Proof(p) => p,
            Self::Package(t, p) => Term::exists(t, p),
        }
    }

    pub fn output(self) -> (Option<Ty>, Term) {
        match self {
            Self::Proof(p) => (None, p),
            Self::Package(t, p) => (Some(t), p),
        }
    }
}

/// A package binder is scoped to its own postcondition.
struct Package {
    name: syn::Ident,
    ty: Type,
    post: Expr,
}

impl syn::parse::Parse for Package {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let name = input.parse()?;
        input.parse::<syn::Token![:]>()?;
        let ty = input.parse()?;
        input.parse::<syn::Token![,]>()?;
        let post = crate::math::formula::proposition(input)?;
        Ok(Self { name, ty, post })
    }
}

impl Scope<'_> {
    pub fn evidence_type(&self, t: &Type) -> Result<Option<EvidenceType>> {
        unannotated_type(t)?;
        match t {
            Type::Paren(p) => self.evidence_type(&p.elem),
            Type::Macro(m) if m.mac.path.is_ident("proof") => {
                let p = m
                    .mac
                    .parse_body_with(crate::math::formula::proposition)
                    .map_err(crate::language::lower::message)?;
                Ok(Some(EvidenceType::Proof(self.prop(&p)?)))
            }
            Type::Macro(m) if m.mac.path.is_ident("exists") => {
                let package = m
                    .mac
                    .parse_body::<Package>()
                    .map_err(crate::language::lower::message)?;
                let ty = self.ty(&package.ty)?;
                let mut inner = self.clone();
                inner.push(package.name.to_string(), ty.clone())?;
                Ok(Some(EvidenceType::Package(ty, inner.prop(&package.post)?)))
            }
            Type::BareFn(f) if Self::proof_result(&f.output) => self.function_type(f).map(Some),
            _ => Ok(None),
        }
    }

    pub fn proof_result(t: &ReturnType) -> bool {
        fn proof(t: &Type) -> bool {
            match t {
                Type::Paren(p) => proof(&p.elem),
                Type::Macro(m) => m.mac.path.is_ident("proof") || m.mac.path.is_ident("exists"),
                Type::BareFn(f) => Scope::proof_result(&f.output),
                _ => false,
            }
        }
        matches!(t, ReturnType::Type(_, t) if proof(t))
    }

    // A higher-order proof parameter has a mathematical telescope of
    // its own. Evidence never increments the de Bruijn value depth.
    fn function_type(&self, f: &TypeBareFn) -> Result<EvidenceType> {
        if f.abi.is_some() || f.unsafety.is_some() || f.lifetimes.is_some() || f.variadic.is_some()
        {
            return Err(error(f, "invalid logical function type"));
        }
        let mut scope = self.clone();
        let mut values = vec![];
        let mut guards = vec![];
        let mut names = std::collections::BTreeSet::new();
        for a in &f.inputs {
            let name = a
                .name
                .as_ref()
                .map(|(n, _)| n.to_string())
                .unwrap_or_default();
            if !name.is_empty() && !names.insert(name.clone()) {
                return Err(error(a, "duplicate proof function parameter"));
            }
            if let Some(guard) = scope.evidence_type(&a.ty)? {
                guards.push(guard.proposition());
            } else {
                if !guards.is_empty() {
                    return Err(error(a, "put mathematical inputs before evidence"));
                }
                let ty = scope.ty(&a.ty)?;
                scope.push(name, ty.clone())?;
                values.push(ty);
            }
        }
        let ReturnType::Type(_, result) = &f.output else {
            return Err(error(f, "missing proof function output"));
        };
        let mut p = scope
            .evidence_type(result)?
            .ok_or("missing proof result")?
            .proposition();
        for h in guards.into_iter().rev() {
            p = Term::imp(h, p);
        }
        for ty in values.into_iter().rev() {
            p = Term::all(ty, p);
        }
        Ok(EvidenceType::Proof(p))
    }
}
