//! BI quantifiers bind ordinary mathematical values. Each scope uses the
//! same proof binders as a proof closure, including weakening under binders.
use super::{Builder, Head, Logic, Names, Proof, Result, Term, Tree, Ty, error};
use crate::language::Parameter;
use crate::logic::{plain, unannotated_pat};
use syn::{Expr, Pat, Stmt};

impl Logic {
    fn quantified<'a>(&self, id: &str, t: &'a Term) -> Option<(&'a Ty, &'a Term)> {
        let ([carrier, domain], model, f) = t.binary_args(id).ok()? else {
            return None;
        };
        (carrier == &self.carrier && model == &self.model).then_some((domain, f))
    }
}

impl Builder<'_, '_, '_> {
    /// A sibling branch cannot refer to a local fact or eigenvariable,
    /// even if it introduces a binder with the same name.
    pub(super) fn scoped(
        &mut self,
        pat: &Pat,
        parameter: Parameter,
        names: &Names,
        inner: impl FnOnce(&mut Self) -> Result<Proof>,
    ) -> Result<String> {
        unannotated_pat(pat)?;
        let name = plain(pat)?;
        if names.contains(&name) {
            return Err(error(pat, format!("duplicate spatial binding `{name}`")));
        }
        let saved = self.parser.frames.clone();
        let shift = matches!(parameter, Parameter::Arbitrary(_));
        let child = self.parser.bind(&self.frame, name, parameter)?;
        let parent = std::mem::replace(&mut self.frame, child);
        let outer = self.logic.model.clone();
        if shift {
            self.logic.model = outer.shift(1)?;
        }
        let result = inner(self)?;
        let node = self.finish(result);
        self.frame = parent;
        self.logic.model = outer;
        self.parser.frames = saved;
        Ok(self
            .parser
            .emit(&self.frame, None, Head::Introduce, vec![node]))
    }

    /// Pure elimination adds a mathematical fact. It cannot justify
    /// discarding the selected assertion in a non-affine model.
    pub(super) fn learn(
        &mut self,
        names: Names,
        tree: Tree,
        goal: &Term,
        pat: &Pat,
        h: &Expr,
        rest: &[Stmt],
    ) -> Result<Proof> {
        let selected = names.select(&tree, &[h])?;
        let source = selected.term(&self.logic);
        let fact = |id| match source.binary_args(id) {
            Ok(([ty], model, phi)) if ty == &self.logic.carrier && model == &self.logic.model => {
                Some(phi)
            }
            _ => None,
        };
        let (phi, rule, consume) = if let Some(phi) = fact("BI.empty") {
            (phi, "empty_elim", true)
        } else if let Some(phi) = fact("BI.pure") {
            (phi, "learn", false)
        } else {
            return Err(error(h, "learn requires a pure assertion or an empty fact"));
        };
        let (start, others) = self.partition(tree, &selected)?;
        let r = others.term(&self.logic);
        let premise = self.scoped(pat, Parameter::Assume(phi.clone()), &names, |b| {
            b.script(
                names.clone(),
                if consume {
                    others
                } else {
                    Tree::pair(selected, others)
                },
                goal,
                rest,
            )
        })?;
        let n = self.rule(rule, &[phi, &r, goal], vec![premise]);
        let step = Proof::checked(start.to.clone(), goal.clone(), n);
        Ok(self.then(start, step))
    }

    pub(super) fn intro_forall(
        &mut self,
        names: Names,
        tree: Tree,
        goal: &Term,
        pat: &Pat,
        rest: &[Stmt],
    ) -> Result<Proof> {
        let (ty, f) = self
            .logic
            .quantified("BI.all_of", goal)
            .ok_or_else(|| error(pat, "intro_forall requires an all_of goal"))?;
        let p = tree.term(&self.logic);
        let body = f.shift(1)?.app(Term::Var(0)).normal()?;
        let h = self.scoped(pat, Parameter::Arbitrary(ty.clone()), &names, |b| {
            b.script(names.clone(), tree.under_binder()?, &body, rest)
        })?;
        let node = self.instance("arbitrary", Some(ty), &[&p, f], vec![h]);
        Ok(Proof::checked(p, goal.clone(), node))
    }

    pub(super) fn specialize(&mut self, p: Term, value: &Expr) -> Result<Proof> {
        let (ty, f) = self
            .logic
            .quantified("BI.all_of", &p)
            .ok_or_else(|| error(value, "specialize requires an all_of hypothesis"))?;
        let (_, x) = self.frame.values.value(value, Some(ty))?;
        let q = f.clone().app(x.clone()).normal()?;
        let n = self.instance("specialize", Some(ty), &[f, &x], vec![]);
        Ok(Proof::checked(p, q, n))
    }

    pub(super) fn witness(
        &mut self,
        names: Names,
        tree: Tree,
        goal: &Term,
        value: &Expr,
        body: &Expr,
    ) -> Result<Proof> {
        let (ty, f) = self
            .logic
            .quantified("BI.some_of", goal)
            .ok_or_else(|| error(value, "witness requires a some_of goal"))?;
        let (_, x) = self.frame.values.value(value, Some(ty))?;
        let q = f.clone().app(x.clone()).normal()?;
        let proof = self.body(names, tree, &q, body)?;
        let n = self.instance("witness", Some(ty), &[f, &x], vec![]);
        Ok(self.then(proof, Proof::checked(q, goal.clone(), n)))
    }

    pub(super) fn unpack(
        &mut self,
        names: Names,
        tree: Tree,
        goal: &Term,
        pat: &Pat,
        h: &Expr,
        rest: &[Stmt],
    ) -> Result<Proof> {
        unannotated_pat(pat)?;
        let Pat::Tuple(pair) = pat else {
            return Err(error(pat, "bind the witness and its spatial hypothesis"));
        };
        if pair.elems.len() != 2 {
            return Err(error(pat, "bind the witness and its spatial hypothesis"));
        }
        let selected = names.select(&tree, &[h])?;
        let source = selected.term(&self.logic);
        let (ty, f) = self
            .logic
            .quantified("BI.some_of", &source)
            .ok_or_else(|| error(h, "unpack requires a some_of hypothesis"))?;
        let (start, others) = self.take(tree, &selected)?;
        let inner = self.scoped(
            &pair.elems[0],
            Parameter::Arbitrary(ty.clone()),
            &names,
            |b| {
                let p = f.shift(1)?.app(Term::Var(0)).normal()?;
                let mut locals = names.clone();
                let new = locals.bind(b, &pair.elems[1], &p)?;
                let tree = match &others {
                    None => new,
                    Some(r) => Tree::pair(new, r.under_binder()?),
                };
                b.script(locals, tree, &goal.shift(1)?, rest)
            },
        )?;
        let n = if let Some(r) = others {
            self.instance(
                "unpack_with",
                Some(ty),
                &[f, &r.term(&self.logic), goal],
                vec![inner],
            )
        } else {
            self.instance("unpack", Some(ty), &[f, goal], vec![inner])
        };
        let step = Proof::checked(start.to.clone(), goal.clone(), n);
        Ok(self.then(start, step))
    }
}
