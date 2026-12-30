//! Lexical mathematical definitions. Elaborate against earlier declarations
//! and substitute before any proof, claim or interface leaves this scope.
use super::Profile;
use crate::{Definition, Result, Term, Ty};

#[derive(Clone, Debug, Default)]
pub struct LocalDefinitions {
    pub(crate) value: Option<Ty>,
    pub(crate) members: Vec<Definition>,
}

impl Profile {
    pub fn with_instance(&self, value: &str, members: &[Definition]) -> Result<Self> {
        let value = match value {
            "Int" => Ty::int(),
            "Nat" => Ty::nat(),
            _ => return Err("expected associated sort Int or Nat".into()),
        };
        let mut local = self.clone();
        local.catalog.check_type(0, &value)?;
        for member in members {
            if !member.id.starts_with("Self.") || member.params != 0 {
                return Err("invalid associated definition".into());
            }
            local.catalog.declare(member)?;
        }
        local.local.value = Some(value);
        local.local.members.extend_from_slice(members);
        Ok(local)
    }

    pub(crate) fn specialize(&self, t: Term) -> Result<Term> {
        if self.local.members.is_empty() {
            return Ok(t);
        }
        // Nested calls can duplicate an argument exponentially even
        // though the declaration graph itself is acyclic.
        let mut budget = 100_000;
        specialize(t, &self.local.members, &mut budget)
    }

    pub(crate) fn abbreviation(&self, name: &str) -> bool {
        self.local.members.iter().any(|m| m.id == name)
    }

    #[cfg(feature = "language")]
    pub(crate) fn declare_local(
        &mut self,
        f: &syn::ItemFn,
        owner: Option<&str>,
    ) -> Result<Option<Definition>> {
        use crate::logic::error;
        let ident = &f.sig.ident;
        let export = match (&f.vis, owner) {
            (syn::Visibility::Inherited, _) => None,
            (syn::Visibility::Public(_), Some(owner)) => Some(format!("{owner}.{ident}")),
            (_, Some(_)) => return Err(error(&f.vis, "expected pub or a private definition")),
            (_, None) => return Err(error(&f.vis, "a local mathematical definition is private")),
        };
        let mut attrs = f.attrs.iter().filter(|a| !a.path().is_ident("doc"));
        if !matches!(attrs.next(), Some(a) if a.path().is_ident("logic") &&
            matches!(a.meta, syn::Meta::Path(_)))
            || attrs.next().is_some()
        {
            return Err(error(
                ident,
                "expected only #[logic] on a local mathematical definition",
            ));
        }
        let [syn::Stmt::Expr(expr, None)] = f.block.stmts.as_slice() else {
            return Err(error(&f.block, "expected one mathematical expression"));
        };
        let id = ident.to_string();
        if matches!(id.as_str(), "forall" | "exists" | "implies") {
            return Err(error(ident, "reserved logical name"));
        }
        let mut definition = self.definition_ast(&id, &f.sig, expr)?;
        self.catalog
            .declare(&definition)
            .map_err(|e| error(ident, e))?;
        // A public definition is closed over private abbreviations, just
        // like a public theorem. It can therefore be checked on its own.
        let member = if let Some(id) = export {
            Some(Definition {
                id,
                body: self.specialize(definition.body.clone())?,
                ..definition.clone()
            })
        } else {
            None
        };
        if let Some(d) = &member {
            self.catalog.declare(d)?;
            self.definitions.push(d.clone());
            // Local references are short aliases for the exported symbol.
            // Keep that symbol under binders and in clients' proof terms.
            definition.body = d.call(
                (0..d.params).map(Ty::Param).collect::<Vec<_>>(),
                (0..d.args.len()).rev().map(Term::Var),
            );
        }
        self.local.members.push(definition);
        Ok(member)
    }
}

/// Expand only fully applied definitions. Substitution works on bound
/// indices, so names in a definition cannot capture the caller's binders.
fn specialize(t: Term, members: &[Definition], budget: &mut usize) -> Result<Term> {
    *budget = budget
        .checked_sub(1)
        .ok_or("local definition expansion is too large")?;
    let mut head = &t;
    while let Term::App(f, _) = head {
        head = f;
    }
    if let Term::Const(id, _) = head
        && let Some(member) = members.iter().find(|d| &d.id == id)
    {
        return specialize(member.unfold(&t)?, members, budget);
    }
    match t {
        Term::App(f, x) => {
            Ok(specialize(*f, members, budget)?.app(specialize(*x, members, budget)?))
        }
        Term::Lam(ty, body) => Ok(Term::lam(ty, specialize(*body, members, budget)?)),
        _ => Ok(t),
    }
}
