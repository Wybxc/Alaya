//! First-order matching in the telescope of an already selected head.
//! There is no tactic, rewrite, overload or proof lookup in the matcher.
use super::{Instantiated, Invocation, Locals, Schema, Scope, bind_types, error};
use alaya::{Result, Term, Ty};
use syn::{Expr, Path};

fn marker(arg: &Expr, name: &str) -> bool {
    matches!(arg, Expr::Call(c) if c.args.is_empty() && c.attrs.is_empty()
        && matches!(&*c.func, Expr::Path(p) if p.qself.is_none() && p.path.is_ident(name)))
}

/// Undo a shift by `count` below the term's own `nested` binders.
/// An index in the removed interval would escape its binder.
fn lower(t: &Term, count: usize, nested: usize) -> Result<Term> {
    Ok(match t {
        Term::Var(i) if *i >= nested => {
            if *i - nested < count {
                return Err("inference: parameter would capture a local binder".into());
            }
            Term::Var(*i - count)
        }
        Term::App(f, x) => lower(f, count, nested)?.app(lower(x, count, nested)?),
        Term::Lam(a, b) => Term::lam(a.clone(), lower(b, count, nested + 1)?),
        _ => t.clone(),
    })
}

/// A cover binds its motive as the last universally quantified
/// parameter. The enclosing proof fixes it, and the case obligations
/// are checked separately by the eliminator.
pub(crate) enum Target<'a> {
    Conclusion(Option<&'a Term>),
    Cover { motive: &'a Term, premises: usize },
}

struct Slots<'s, 'a> {
    scope: &'s Scope<'a>,
    locals: &'s Locals,
    types: Vec<Option<Ty>>,
    domains: Vec<Ty>,
    values: Vec<Option<Term>>,
}

impl Slots<'_, '_> {
    fn assign(&mut self, i: usize, actual: Term) -> Result<()> {
        if let Some(previous) = &self.values[i] {
            if !self
                .locals
                .agrees(self.scope.vars.len(), 0, previous, &actual)?
            {
                return Err(format!(
                    "inference: conflicting mathematical parameter {}",
                    i + 1
                ));
            }
            return Ok(());
        }
        let vars = self
            .scope
            .vars
            .iter()
            .rev()
            .map(|v| v.1.clone())
            .collect::<Vec<_>>();
        let ty = self
            .scope
            .profile
            .catalog
            .infer(self.scope.params.len(), &vars, &actual)?;
        bind_types(&self.domains[i], &ty, &mut self.types)?;
        self.values[i] = Some(actual);
        Ok(())
    }

    fn constrain(&mut self, pattern: &Term, actual: &Term, depth: usize) -> Result<()> {
        let n = self.values.len();
        let outer = self.scope.vars.len();
        if let Some(x) = self.locals.unfold(outer, depth + n, pattern)? {
            return self.constrain(&x, actual, depth);
        }
        if let Some(y) = self.locals.unfold(outer, depth, actual)? {
            return self.constrain(pattern, &y, depth);
        }
        match (pattern, actual) {
            (Term::Var(i), _) if *i >= depth && *i - depth < n => {
                self.assign(n - 1 - (*i - depth), lower(actual, depth, 0)?)
            }
            (Term::Var(i), Term::Var(j)) if (if *i < depth { *i } else { *i - n }) == *j => Ok(()),
            (Term::Const(f, ts), Term::Const(g, us)) if f == g && ts.len() == us.len() => {
                for (t, u) in ts.iter().zip(us) {
                    bind_types(t, u, &mut self.types)?;
                }
                Ok(())
            }
            (Term::App(f, x), Term::App(g, y)) => {
                self.constrain(f, g, depth)?;
                self.constrain(x, y, depth)
            }
            (Term::Lam(t, b), Term::Lam(u, c)) => {
                bind_types(t, u, &mut self.types)?;
                self.constrain(b, c, depth + 1)
            }
            _ => {
                Err("inference: incompatible proposition shapes, supply explicit parameters".into())
            }
        }
    }
}

impl Schema {
    pub(crate) fn hypothesis(name: String, params: usize, statement: Term) -> Self {
        Self {
            id: name,
            local: true,
            params,
            statement,
            shape: None,
        }
    }

    /// A bare proof function denotes its *whole* quantified proposition.
    /// Only type parameters may be recovered here. No value slot, witness
    /// or premise can be inserted while passing the function as evidence.
    pub(crate) fn reference(
        &self,
        scope: &Scope<'_>,
        locals: &Locals,
        path: &Path,
        goal: Option<&Term>,
    ) -> Result<Option<Instantiated>> {
        let mut slots = Slots {
            scope,
            locals,
            types: self.types(scope, path)?,
            domains: vec![],
            values: vec![],
        };
        if slots.types.iter().any(Option::is_none)
            && let Some(expected) = goal
        {
            slots
                .constrain(&self.statement, expected, 0)
                .map_err(|e| error(path, e))?;
        }
        let Some(types) = slots.types.into_iter().collect::<Option<Vec<_>>>() else {
            return Ok(None);
        };
        Ok(Some(Instantiated {
            formula: self.statement.instantiate(&types)?,
            invocation: Invocation(self.id.clone(), types, vec![]),
        }))
    }

    /// Recover only a prefix of mathematical arguments. Proof positions
    /// are never inserted. An explicit value can be left open with infer().
    pub(crate) fn recover(
        &self,
        scope: &Scope<'_>,
        locals: &Locals,
        path: &Path,
        args: &[&Expr],
        target: Target<'_>,
        evidence: impl Fn(&Expr) -> Result<Option<Term>>,
    ) -> Result<(Instantiated, usize)> {
        let domains = self.domains();
        let (goal, motive, limit) = match target {
            Target::Conclusion(p) => (p, None, self.shape.map(|s| s.1)),
            Target::Cover { motive, premises } => {
                if domains.last() != Some(&Ty::Prop) {
                    return Err(error(path, "cover must quantify over the goal"));
                }
                (None, Some(motive), Some(premises))
            }
        };
        let m = domains.len() - usize::from(motive.is_some());
        let mut q = &self.statement;
        for _ in &domains {
            q = q.bind("Forall")?.1;
        }
        let mut premises = vec![];
        while limit.is_none_or(|n| premises.len() < n)
            && let Ok((_, p, rest)) = q.binary_args("Imp")
        {
            premises.push(p);
            q = rest;
        }
        let k = premises.len();
        if limit.is_some_and(|required| k != required) {
            return Err(error(path, "incomplete premise telescope"));
        }
        let n = if args.len() == m + k {
            m
        } else if args.len() == k {
            0
        } else {
            return Err(error(
                path,
                format!(
                    "inference: ambiguous or missing arguments for {}, supply all {m} mathematical positions and {k} proofs, or just the {k} proofs",
                    self.id
                ),
            ));
        };
        let mut slots = Slots {
            scope,
            locals,
            types: self.types(scope, path)?,
            domains,
            values: vec![None; m],
        };
        if let Some(p) = motive {
            slots.values.push(Some(p.clone()));
        }
        let (values, proofs) = args.split_at(n);
        let is_variable = |x: &Expr| {
            let Expr::Path(p) = x else { return false };
            p.path
                .get_ident()
                .is_some_and(|id| scope.vars.iter().any(|(n, _)| id == n))
        };
        if n == 0
            && m != 0
            && let Some(arg) = proofs.iter().find(|e| is_variable(e))
        {
            return Err(error(
                arg,
                "a value cannot replace a missing proof argument",
            ));
        }
        if let Some(arg) = values
            .iter()
            .find(|x| matches!(x, Expr::Infer(_)) || marker(x, "auto"))
        {
            return Err(error(
                arg,
                "a mathematical parameter uses infer(), not a proof hole",
            ));
        }
        if let Some(arg) = proofs.iter().find(|x| marker(x, "infer")) {
            return Err(error(arg, "infer() cannot supply evidence"));
        }
        let missing_values = n < m || values.iter().any(|x| marker(x, "infer"));
        // Give an already complete specialization priority. The expected
        // proposition can contain let abbreviations and branch variables
        // that are substituted only by the independent planner.
        if !missing_values {
            match self.apply(scope, path, values) {
                Ok(app) => return Ok((app, n)),
                Err(e) if slots.types.iter().all(Option::is_some) => return Err(e),
                Err(_) => {} // A type may be fixed by a premise or the result.
            }
        }
        if missing_values || slots.types.iter().any(Option::is_none) {
            for (p, arg) in premises.iter().zip(proofs) {
                if let Some(known) = evidence(arg)? {
                    slots.constrain(p, &known, 0).map_err(|e| error(arg, e))?;
                }
            }
            if let Some(target) = goal
                && (missing_values || slots.types.iter().any(Option::is_none))
            {
                slots.constrain(q, target, 0).map_err(|e| error(path, e))?;
            }
        }
        for (i, arg) in values.iter().enumerate() {
            if marker(arg, "infer") {
                continue;
            }
            let ts: Option<Vec<_>> = slots.types.iter().cloned().collect();
            let expected = ts
                .as_ref()
                .map(|ts| slots.domains[i].instantiate(ts))
                .transpose()?;
            let (_, value) = scope.value(arg, expected.as_ref())?;
            slots.assign(i, value).map_err(|e| error(arg, e))?;
        }
        let types = slots
            .types
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| {
                error(
                    path,
                    format!(
                        "inference: unresolved type arguments for {}, use explicit type arguments",
                        self.id
                    ),
                )
            })?;
        let mut actuals = vec![];
        for (i, value) in slots.values.into_iter().take(m).enumerate() {
            let Some(value) = value else {
                return Err(error(
                    path,
                    format!(
                        "inference: unresolved mathematical parameter {} of {}, supply it explicitly",
                        i + 1,
                        self.id
                    ),
                ));
            };
            actuals.push(value);
        }
        let formula = self.statement.instantiate(&types)?.specialize(&actuals)?;
        Ok((
            Instantiated {
                invocation: Invocation(self.id.clone(), types, actuals),
                formula,
            },
            n,
        ))
    }
}
