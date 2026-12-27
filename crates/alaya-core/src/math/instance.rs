//! Mathematical scope of an implementation. No changes to the ambient
//! catalog, and no abstract Self symbols in a published proof.
use super::Profile;
use crate::{Definition, Result, Term, Ty};

#[derive(Clone, Debug)]
pub struct Instance {
    pub(crate) value: Ty,
    members: Vec<Definition>,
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
        local.instance = Some(Instance {
            value,
            members: members.to_vec(),
        });
        Ok(local)
    }

    pub(crate) fn specialize(&self, t: Term) -> Result<Term> {
        match &self.instance {
            None => Ok(t),
            Some(instance) => specialize(t, &instance.members),
        }
    }
}

/// Expand only fully applied ghost members. Substitution works on bound
/// indices, so names in a definition cannot capture the caller's binders.
fn specialize(t: Term, members: &[Definition]) -> Result<Term> {
    if members.is_empty() {
        return Ok(t);
    }
    let mut head = &t;
    while let Term::App(f, _) = head {
        head = f;
    }
    if let Term::Const(id, _) = head
        && let Some(member) = members.iter().find(|d| &d.id == id)
    {
        return specialize(member.unfold(&t)?, members);
    }
    match t {
        Term::App(f, x) => Ok(specialize(*f, members)?.app(specialize(*x, members)?)),
        Term::Lam(ty, body) => Ok(Term::lam(ty, specialize(*body, members)?)),
        _ => Ok(t),
    }
}
