//! Instantiate only nominal variables behind thin pointers. The compiler
//! already checked that no layout or instruction depends on their size.
//! Every instance has a full CFG and is independently checked. No proof
//! about one instantiation is cast to a different Rust signature.
use super::{Callee, DefinitionId, LinkedFunction};
use crate::{
    annotation::{Application, Argument, Assertion, Explicit, ProofExpression, Site},
    cfg::{Statement, Terminator},
    types::{RustType, TypeKind},
};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

struct Substitution<'a> {
    types: &'a [String],
    used: bool,
}

impl Substitution<'_> {
    // A nominal path consists of DefPathHashes and scalar or parameter
    // tokens separated by angle brackets. Match entire tokens. A type
    // argument can appear at several levels of a recursive nominal type.
    fn nominal(&mut self, path: &mut String) -> Result<()> {
        let mut out = String::new();
        for part in path.split_inclusive(['<', '>']) {
            let token = part.trim_end_matches(['<', '>']);
            if let Some(index) = token.strip_prefix("param") {
                let value = index
                    .parse::<usize>()
                    .ok()
                    .and_then(|i| self.types.get(i))
                    .ok_or_else(|| format!("unbound Rust type {token}"))?;
                out.push_str(value);
                self.used = true;
            } else {
                out.push_str(token);
            }
            out.push_str(&part[token.len()..]);
        }
        *path = out;
        Ok(())
    }

    fn ty(&mut self, ty: &mut RustType) -> Result<()> {
        match &mut ty.kind {
            TypeKind::Boxed(path, _, _) => {
                // Box<T> itself may gain a type-directed destructor or
                // an implicit resource contract. Such instances need a
                // concrete layout from rustc, not a nominal substitution.
                if path.starts_with("param") {
                    return Err("a generic box payload requires a concrete drop layout".into());
                }
                self.nominal(path)?;
            }
            TypeKind::ElementLoan(root, el, _) => {
                self.ty(root)?;
                self.ty(el)?;
            }
            TypeKind::Projected(root, el, _) => {
                self.nominal(root)?;
                self.nominal(el)?;
            }
            TypeKind::Tuple(fs) | TypeKind::Struct(_, fs, _) => {
                for f in fs {
                    self.ty(&mut f.ty)?;
                }
            }
            TypeKind::Array(inner, _)
            | TypeKind::Mutable(inner)
            | TypeKind::Shared(inner)
            | TypeKind::DataPtr(_, inner)
            | TypeKind::Raw(inner)
            | TypeKind::Slice(inner, _) => self.ty(inner)?,
            TypeKind::Atomic(_)
            | TypeKind::Int(_)
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Operation
            | TypeKind::Enum(..) => {}
        }
        Ok(())
    }

    fn application(&mut self, a: &mut Application) -> Result<()> {
        for arg in &mut a.1 {
            if let Argument::Member(_, ty)
            | Argument::Buffer(ty)
            | Argument::Array(ty)
            | Argument::Allocation(ty) = arg
            {
                self.ty(ty)?;
            }
        }
        Ok(())
    }

    fn body(&mut self, item: &mut LinkedFunction) -> Result<()> {
        let f = &mut item.function;
        let b = &mut f.body;
        self.ty(&mut b.signature.result)?;
        for t in b.signature.parameters.iter_mut().chain(&mut b.locals) {
            self.ty(t)?;
        }
        for block in &mut b.blocks {
            for stmt in &mut block.statements {
                if let Statement::ReadMember(_, _, field) | Statement::StoreMember(_, field, _) =
                    stmt
                {
                    self.ty(&mut field.ty)?;
                }
            }
            if let Terminator::LoadMember(_, field, ..) = &mut block.terminator {
                self.ty(&mut field.ty)?;
            }
        }
        for site in &mut f.annotations.proofs {
            let steps = match site {
                Site::Assertion(_, _, assertion, _, steps) => {
                    let (a, b) = match assertion {
                        Assertion::Contract(_, a, b) => (a, Some(b)),
                        Assertion::Invariant(_, a, b) => (a, b.as_mut()),
                    };
                    self.application(a)?;
                    if let Some(b) = b {
                        self.application(b)?;
                    }
                    steps
                }
                Site::ApplySpec(_, _, steps, ..) | Site::Proof(_, _, steps) => steps,
            };
            for (_, step) in steps {
                if let ProofExpression::Explicit(Explicit::Checkpoint(a, _)) = step {
                    self.application(a)?;
                }
            }
        }
        if self.used && !f.operations.is_empty() {
            return Err(
                "generic pointers with operation slots require a concrete signature".into(),
            );
        }
        Ok(())
    }
}

type Key = (DefinitionId, Vec<String>);

fn resolve(
    imports: &mut [Callee],
    ids: &BTreeMap<Key, DefinitionId>,
    args: Option<&[String]>,
) -> Result<()> {
    for target in imports {
        let id = match target {
            Callee::Instance { function, types } => *ids
                .get(&(*function, types.clone()))
                .ok_or("missing type instance")?,
            Callee::Direct(id) if let Some(ts) = args => {
                ids.get(&(*id, ts.to_vec())).copied().unwrap_or(*id)
            }
            _ => continue,
        };
        *target = Callee::Direct(id);
    }
    Ok(())
}

/// Share an instance at all calls with the same compiler identity and
/// arguments. Plain calls inside a template either reference a concrete
/// procedure or pass the same parameters in order, checked at extraction.
pub(super) fn materialize(functions: &mut Vec<LinkedFunction>) -> Result<()> {
    let mut pending: BTreeSet<Key> = functions
        .iter()
        .flat_map(|f| &f.imports)
        .filter_map(|target| {
            if let Callee::Instance { function, types } = target {
                Some((*function, types.clone()))
            } else {
                None
            }
        })
        .collect();
    if pending.is_empty() {
        return Ok(());
    }
    let templates: BTreeMap<_, _> = functions.iter().map(|f| (f.identity, f)).collect();
    if functions
        .iter()
        .flat_map(|f| &f.imports)
        .flat_map(Callee::dependencies)
        .any(|d| !templates.contains_key(&d))
    {
        return Err("unresolved import before type instantiation".into());
    }
    let mut instances = BTreeMap::new();
    let mut visited = BTreeSet::new();
    while let Some(key) = pending.pop_first() {
        if !visited.insert(key.clone()) {
            continue;
        }
        let (id, types) = &key;
        let mut item = (*templates.get(id).ok_or("unresolved generic definition")?).clone();
        let mut subst = Substitution { types, used: false };
        subst.body(&mut item)?;
        if !subst.used {
            continue;
        }
        item.function
            .name
            .push_str(&format!("::<{}>", types.join(",")));
        pending.extend(item.imports.iter().filter_map(|target| match target {
            Callee::Direct(k) => Some((*k, types.clone())),
            _ => None,
        }));
        instances.insert(key, item);
    }
    // The extra identities are local to this closed graph. They cannot
    // shadow a definition (or be used to look one up in another crate).
    let mut fresh = (0..=u64::MAX)
        .map(|n| DefinitionId::new(u64::MAX, n))
        .filter(|id| !templates.contains_key(id));
    let mut ids = BTreeMap::new();
    for (key, item) in &mut instances {
        item.identity = fresh.next().ok_or("no available instance id")?;
        ids.insert(key.clone(), item.identity);
    }
    let mut after: BTreeMap<_, Vec<_>> = BTreeMap::new();
    for ((template, types), mut item) in instances {
        resolve(&mut item.imports, &ids, Some(&types))?;
        after.entry(template).or_default().push(item);
    }
    let mut out = Vec::with_capacity(functions.len() + ids.len());
    for mut f in functions.drain(..) {
        resolve(&mut f.imports, &ids, None)?;
        let extra = after.remove(&f.identity);
        out.push(f);
        out.extend(extra.into_iter().flatten());
    }
    *functions = out;
    Ok(())
}
