mod recover;
pub(crate) use recover::Target;

use crate::{
    Invocation, Law,
    logic::{Scope, error, path},
};
use alaya::{Result, Term, Ty};
use syn::{Expr, ExprCall, Path};

#[derive(Clone)]
pub(crate) struct Context<'a> {
    pub scope: Scope<'a>,
    pub imports: &'a [Law],
    // Only declarations introduced by the current source in lexical order.
    pub laws: Vec<Law>,
    pub facts: Locals,
    pub result: Option<Ty>,
    pub current: String,
    pub explicit: bool,
}

fn bind_types(pattern: &Ty, ty: &Ty, values: &mut [Option<Ty>]) -> Result<()> {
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

impl Context<'_> {
    pub fn linked(&self) -> impl Iterator<Item = &Law> {
        self.laws.iter().chain(self.imports)
    }

    /// Select a declaration before inspecting the arguments, the goal or
    /// any permission mask. A qualified Rust path can still be ambiguous
    /// if two distinct linked identifiers have that same spelling.
    pub fn rule_id(&self, p: &Path) -> Result<Option<String>> {
        let id = path(p)?;
        let qualified = id.contains('.');
        // The first match from the inside wins only among lexical
        // declarations. An imported path never acquires local priority.
        if !qualified
            && let Some(law) = self
                .laws
                .iter()
                .rev()
                .find(|d| d.id.rsplit("::").next() == Some(id.as_str()))
        {
            return Ok(Some(law.id.clone()));
        }
        let rust = id.replace('.', "::");
        let mut candidates: Vec<_> = self
            .linked()
            .map(|d| d.id.as_str())
            .chain(
                self.scope
                    .profile
                    .catalog
                    .rules
                    .iter()
                    .map(|r| r.id.as_str()),
            )
            .filter(|s| {
                *s == rust
                    || *s == id
                    || (!qualified && s.rsplit(['.', ':']).next() == Some(id.as_str()))
            })
            .collect();
        match candidates.as_slice() {
            [] => Ok(None),
            [name] => Ok(Some((*name).to_owned())),
            _ => {
                candidates.sort_unstable();
                let help = if qualified {
                    "conflicting linked names"
                } else {
                    "use a qualified path"
                };
                Err(error(p, format!("ambiguous {id}, {help}: {candidates:?}")))
            }
        }
    }

    /// Local proof functions and other lexical inputs occupy one name
    /// space. Global names can always be qualified at their use site.
    pub fn local_function(&self, name: &str) -> bool {
        self.explicit
            && self
                .facts
                .lemmas
                .keys()
                .any(|id| id.rsplit("::").next() == Some(name))
    }

    pub fn permission(&self, p: &Path) -> Result<String> {
        let id = path(p)?;
        if self.facts.contains(&id) {
            return Ok(id);
        }
        self.rule_id(p)?
            .ok_or_else(|| error(p, format!("using: unknown fact or theorem {id}")))
    }
}

/// All applications draw their telescope from a declared law, a named
/// local proposition or a registered signature. This table is a hint for
/// elaboration. Only Lean's scoped judgment can grant access.
#[derive(Clone, Default)]
pub(crate) struct Locals {
    goal: Option<(usize, Term)>,
    facts: std::collections::BTreeMap<String, (usize, Term)>,
    lemmas: std::collections::BTreeMap<String, usize>,
    // Level of the defined variable -> (depth of definition, right hand side).
    abbreviations: std::collections::BTreeMap<usize, (usize, Term)>,
    induct_on: Option<usize>,
    // The nearest induction survives ordinary local bindings and blocks.
    // A match clears induct_on after introducing its fields, not this ID.
    induction: Option<String>,
}

impl Locals {
    pub(crate) fn starting_induction(&self) -> bool {
        self.induct_on.is_some()
    }

    pub(crate) fn abbreviate(&mut self, depth: usize, value: Term) {
        self.abbreviations.insert(depth, (depth, value));
    }

    /// Only the initial structural match replaces an argument by a
    /// constructor. Ordinary case analysis merely adds an equality.
    /// The fields are fresh, so this definition cannot be cyclic.
    pub(crate) fn enter_arm(&mut self, depth: usize, equation: &Term) -> Result<()> {
        let Some(level) = self.induct_on.take() else {
            return Ok(());
        };
        let (_, lhs, rhs) = equation.equation()?;
        if level < depth && *lhs == Term::Var(depth - 1 - level) {
            self.abbreviations.insert(level, (depth, rhs.clone()));
        }
        Ok(())
    }

    /// Mathematical lets and structural scrutinees have definitions.
    /// Package witnesses and fresh constructor fields never do.
    fn unfold(&self, depth: usize, binders: usize, t: &Term) -> Result<Option<Term>> {
        let Term::Var(i) = t else { return Ok(None) };
        let Some(level) = i
            .checked_sub(binders)
            .and_then(|j| depth.checked_sub(j + 1))
        else {
            return Ok(None);
        };
        self.abbreviations
            .get(&level)
            .map(|(at, x)| {
                x.shift(
                    (depth + binders)
                        .checked_sub(*at)
                        .ok_or("out-of-scope definition")?,
                )
            })
            .transpose()
    }

    /// Reveal just the head constructor of a lexical abbreviation.
    /// Binder bodies and opaque mathematical functions are untouched.
    pub(crate) fn head<'t>(&self, depth: usize, t: &'t Term) -> Result<std::borrow::Cow<'t, Term>> {
        let mut term = std::borrow::Cow::Borrowed(t);
        while let Some(v) = self.unfold(depth, 0, &term)? {
            term = std::borrow::Cow::Owned(v);
        }
        Ok(term)
    }

    pub(crate) fn agrees(&self, depth: usize, binders: usize, a: &Term, b: &Term) -> Result<bool> {
        if a == b {
            return Ok(true);
        }
        if let Some(x) = self.unfold(depth, binders, a)? {
            return self.agrees(depth, binders, &x, b);
        }
        if let Some(y) = self.unfold(depth, binders, b)? {
            return self.agrees(depth, binders, a, &y);
        }
        match (a, b) {
            (Term::App(f, x), Term::App(g, y)) => {
                Ok(self.agrees(depth, binders, f, g)? && self.agrees(depth, binders, x, y)?)
            }
            (Term::Lam(t, p), Term::Lam(u, q)) if t == u => self.agrees(depth, binders + 1, p, q),
            _ => Ok(false),
        }
    }

    pub fn contains(&self, name: &str) -> bool {
        self.facts.contains_key(name)
    }

    pub fn get(&self, name: &str, depth: usize) -> Result<Option<Term>> {
        self.facts
            .get(name)
            .map(|(n, p)| p.shift(depth.checked_sub(*n).ok_or("out-of-scope hypothesis")?))
            .transpose()
    }
}

pub(crate) struct Schema {
    pub id: String,
    pub local: bool,
    params: usize,
    statement: Term,
    // A declared contract may have an implication or quantifier in
    // its postcondition, which is not one of its incoming arguments.
    shape: Option<(usize, usize, bool)>,
}

pub(crate) struct Instantiated {
    pub invocation: Invocation,
    pub formula: Term,
}

pub(crate) struct Call {
    pub invocation: Invocation,
    pub result: Option<Ty>,
    pub post: Term,
}

impl Schema {
    fn domains(&self) -> Vec<Ty> {
        let mut p = &self.statement;
        let mut inputs = vec![];
        while self.shape.is_none_or(|s| inputs.len() < s.0)
            && let Ok((t, body)) = p.bind("Forall")
        {
            inputs.push(t.clone());
            p = body;
        }
        inputs
    }

    fn types(&self, scope: &Scope<'_>, path: &Path) -> Result<Vec<Option<Ty>>> {
        let supplied = scope.type_args(path)?;
        Ok(if self.local {
            let inherited: Vec<_> = (0..self.params).map(Ty::Param).collect();
            if !supplied.is_empty() && supplied != inherited {
                return Err(error(path, "a local lemma inherits its type arguments"));
            }
            inherited.into_iter().map(Some).collect()
        } else if supplied.is_empty() {
            vec![None; self.params]
        } else if supplied.len() == self.params {
            supplied.into_iter().map(Some).collect()
        } else {
            return Err(error(path, format!("wrong type arity for {}", self.id)));
        })
    }

    pub fn apply(&self, scope: &Scope<'_>, path: &Path, args: &[&Expr]) -> Result<Instantiated> {
        let mut subst = self.types(scope, path)?;
        let mut values = vec![];
        for (arg, dom) in args.iter().zip(self.domains()) {
            let solved: Option<Vec<_>> = subst.iter().cloned().collect();
            let expected = solved.as_ref().map(|ts| dom.instantiate(ts)).transpose()?;
            let (ty, term) = scope.value(arg, expected.as_ref())?;
            bind_types(&dom, &ty, &mut subst).map_err(|e| error(arg, e))?;
            values.push(term);
        }
        let ts: Option<Vec<_>> = subst.into_iter().collect();
        let ts = ts.ok_or_else(|| {
            error(
                path,
                format!("supply explicit type arguments for {}", self.id),
            )
        })?;
        let formula = self.statement.instantiate(&ts)?.specialize(&values)?;
        Ok(Instantiated {
            invocation: Invocation(self.id.clone(), ts, values),
            formula,
        })
    }
}

impl Context<'_> {
    pub fn begin(&mut self, law: &Law) {
        self.current = law.id.clone();
        if law.decreases.is_some() {
            self.facts.induction = Some(law.id.clone());
        }
        self.result = law.result.clone();
        let depth = self.scope.vars.len();
        self.facts.goal = Some((depth, law.goal()));
        self.facts.induct_on = law
            .decreases
            .and_then(|i| depth.checked_sub(law.args.len())?.checked_add(i));
    }

    pub(crate) fn structural(&self, id: &str) -> bool {
        id == self.current || self.facts.induction.as_deref() == Some(id)
    }

    pub fn goal(&self) -> Result<Term> {
        let (depth, p) = self
            .facts
            .goal
            .as_ref()
            .ok_or("case outside proof program")?;
        p.shift(
            self.scope
                .vars
                .len()
                .checked_sub(*depth)
                .ok_or("out-of-scope goal")?,
        )
    }

    pub fn push_value(&mut self, name: String, ty: Ty) -> Result<()> {
        if self.local_function(&name) {
            return Err(format!(
                "scope: {name} already denotes a local proof function"
            ));
        }
        if self.explicit && self.facts.contains(&name) {
            return Err(format!("scope: {name} already denotes evidence"));
        }
        self.scope.push(name, ty)
    }

    pub fn note(&mut self, name: &str, p: Term) -> Result<()> {
        if self.local_function(name) {
            return Err(format!(
                "scope: {name} already denotes a local proof function"
            ));
        }
        if self.explicit && !name.is_empty() && self.scope.vars.iter().any(|(x, _)| x == name) {
            return Err(format!("scope: {name} already denotes a value"));
        }
        if !name.is_empty()
            && self
                .facts
                .facts
                .insert(name.to_owned(), (self.scope.vars.len(), p))
                .is_some()
        {
            return Err(format!("scope: duplicate fact {name}"));
        }
        Ok(())
    }

    pub fn local(&mut self, d: &Law) {
        self.facts
            .lemmas
            .insert(d.id.clone(), self.scope.vars.len());
        self.laws.push(d.clone());
    }

    pub fn schema(&self, path: &Path, depth: usize) -> Result<Option<Schema>> {
        let Some(id) = self.rule_id(path)? else {
            return Ok(None);
        };
        let at = self.facts.lemmas.get(&id);
        let (params, statement, shape) = if let Some(d) = self.linked().find(|l| l.id == id) {
            let delta = depth
                .checked_sub(at.copied().unwrap_or(depth))
                .ok_or("out-of-scope lemma")?;
            (
                d.params,
                d.statement().shift(delta)?,
                Some((d.args.len(), d.requires.len(), d.result.is_some())),
            )
        } else {
            let r = self.scope.profile.catalog.theorem(&id)?;
            (r.params, r.statement.clone(), None)
        };
        Ok(Some(Schema {
            id,
            local: at.is_some(),
            params,
            statement,
            shape,
        }))
    }

    pub fn invoke(&self, c: &ExprCall) -> Result<Option<Call>> {
        crate::logic::unannotated(&c.func)?;
        let Expr::Path(f) = c.func.as_ref() else {
            return Ok(None);
        };
        if f.qself.is_some() {
            return Err(error(f, "qualified self is unsupported in proof calls"));
        }
        let Some(schema) = self.schema(&f.path, self.scope.vars.len())? else {
            return Ok(None);
        };
        let arity = schema.shape.map_or_else(|| schema.domains().len(), |s| s.0);
        if arity != c.args.len() {
            return Err(error(
                c,
                format!("arity: {} expects {arity} arguments", schema.id),
            ));
        }
        let Instantiated {
            invocation,
            formula,
        } = schema.apply(&self.scope, &f.path, &c.args.iter().collect::<Vec<_>>())?;
        let mut p = &formula;
        if let Some((_, count, _)) = schema.shape {
            for _ in 0..count {
                p = p.binary_args("Imp")?.2;
            }
        } else {
            while let Ok((_, _, rest)) = p.binary_args("Imp") {
                p = rest;
            }
        }
        let (result, post) = if schema.shape.is_none_or(|s| s.2)
            && let Ok((ty, body)) = p.bind("Exists")
        {
            (Some(ty.clone()), body.clone())
        } else {
            (None, p.clone())
        };
        Ok(Some(Call {
            invocation,
            result,
            post,
        }))
    }
}
