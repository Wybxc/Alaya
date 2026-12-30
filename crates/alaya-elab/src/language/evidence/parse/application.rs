//! One telescope for registered rules, local functions and quantified
//! evidence parameters. Synthesis and checking use the same elimination
//! sequence. The checker independently validates all applications.
use super::{Context, Frame, Head, Parameter, Parser, call_path, error, path};
use crate::language::{Invocation, calls::Schema};
use crate::{Result, Term, Ty};
use syn::{Expr, ExprCall};

impl Frame<'_> {
    pub(super) fn premise(&self, name: &str) -> Result<Option<(Head, Term)>> {
        let (mut index, mut depth) = (0, 0);
        for (n, param) in self.path.iter().rev() {
            match param {
                Parameter::Arbitrary(_) => depth += 1,
                Parameter::Assume(p) if n == name => {
                    return Ok(Some((Head::Premise(index), p.shift(depth)?)));
                }
                Parameter::Assume(_) => index += 1,
            }
        }
        Ok(None)
    }
}

enum Argument<'a> {
    Values(Vec<Term>),
    Evidence(&'a Expr, Term),
}

struct Application<'a> {
    head: Head,
    steps: Vec<Argument<'a>>,
    result: Term,
}

impl Application<'_> {
    /// Retain the full instantiation and each authored premise. The
    /// planner independently resolves the invocation in the current scope.
    fn invoke(
        self,
        ctx: &Context<'_>,
        c: &ExprCall,
        hint: &mut crate::language::Hint,
    ) -> Result<Invocation> {
        let Head::Rule(id, types) = self.head else {
            return Err(error(c, "ambiguous invocation"));
        };
        let law = ctx
            .linked()
            .find(|law| law.id == id)
            .ok_or("missing declaration")?;
        if ctx.structural(&id) && law.decreases.is_none() {
            return Err(error(c, "a recursive result needs a decreasing parameter"));
        }
        let mut values = vec![];
        for arg in self.steps {
            match arg {
                Argument::Values(xs) => values.extend(xs),
                Argument::Evidence(term, p) => {
                    crate::language::evidence::add_at(hint, ctx, term, Some(&p))?
                }
            }
        }
        if hint.2.len() != law.requires.len() || values.len() != law.args.len() {
            return Err(error(c, "missing explicit premise or argument"));
        }
        Ok(Invocation(id, types, values))
    }
}

impl Context<'_> {
    fn assumption(
        &self,
        f: &Frame<'_>,
        symbol: &syn::Path,
        name: &str,
    ) -> Result<Option<(Head, Term)>> {
        let local = match f.premise(name)? {
            Some(p) => Some(p),
            None => self
                .facts
                .get(name, f.values.vars.len())?
                .map(|p| (Head::LocalFact(name.to_owned()), p)),
        };
        if local.is_some() && !f.values.type_args(symbol)?.is_empty() {
            return Err(error(symbol, "a hypothesis is monomorphic"));
        }
        Ok(local)
    }

    /// Lexical variables have priority over registered names. An abstract
    /// value does not become a lemma merely because a rule shares its name.
    pub(super) fn reference(
        &self,
        f: &Frame<'_>,
        symbol: &syn::Path,
        goal: Option<&Term>,
        required: bool,
    ) -> Result<Option<(Head, Term)>> {
        let name = path(symbol)?;
        let depth = f.values.vars.len();
        let assumption = self.assumption(f, symbol, &name)?;
        if assumption.is_some() {
            return Ok(assumption);
        }
        if self.quoted || f.values.vars.iter().any(|(v, _)| *v == name) {
            return Ok(None);
        }
        let Some(schema) = self.schema(symbol, depth)? else {
            return Ok(None);
        };
        if self.structural(&schema.id) {
            return Err(error(
                symbol,
                "cannot pass a recursive reference as evidence",
            ));
        }
        let Some(app) = schema.reference(&f.values, &self.facts, symbol, goal)? else {
            return if required {
                Err(error(
                    symbol,
                    "supply type arguments for the proof function",
                ))
            } else {
                Ok(None)
            };
        };
        let Invocation(id, types, _) = app.invocation;
        let head = if schema.local {
            Head::LocalFact(id)
        } else {
            Head::Rule(id, types)
        };
        Ok(Some((head, app.formula)))
    }

    fn application<'e>(
        &self,
        f: &Frame<'_>,
        c: &'e ExprCall,
        goal: Option<&Term>,
    ) -> Result<Option<Application<'e>>> {
        let scope = &f.values;
        let symbol = call_path(c)?;
        let name = path(symbol)?;
        let depth = scope.vars.len();
        let args = c.args.iter().collect::<Vec<_>>();
        let assumption = self.assumption(f, symbol, &name)?;
        let recover = |s: &Schema| {
            s.recover(
                scope,
                &self.facts,
                symbol,
                &args,
                crate::language::calls::Target::Conclusion(goal),
                |e| self.synthesize(f, e),
            )
        };
        let (head, values, mut p, consumed) = if let Some((op, p)) = assumption {
            if !self.quoted {
                let schema = Schema::hypothesis(name.clone(), scope.params.len(), p);
                let (app, n) = recover(&schema)?;
                (op, app.invocation.2, app.formula, n)
            } else {
                (op, vec![], p, 0)
            }
        } else {
            if !self.quoted && scope.vars.iter().any(|(n, _)| *n == name) {
                return Ok(None);
            }
            let Some(schema) = self.schema(symbol, depth)? else {
                return Ok(None);
            };
            let (instance, n) = if !self.quoted {
                recover(&schema)?
            } else {
                let app = schema.apply(scope, symbol, &args)?;
                let n = app.invocation.2.len();
                (app, n)
            };
            let Invocation(id, types, values) = instance.invocation;
            let op = if schema.local {
                Head::LocalFact(id)
            } else {
                Head::Rule(id, types)
            };
            (op, values, instance.formula, n)
        };
        let mut steps = vec![];
        if !values.is_empty() {
            steps.push(Argument::Values(values));
        }
        for arg in args.into_iter().skip(consumed) {
            if let Ok((a, body)) = p.bind("Forall") {
                let (_, value) = scope.value(arg, Some(a))?;
                p = body.open(&value)?;
                steps.push(Argument::Values(vec![value]));
            } else if let Ok((_, required, rest)) = p.binary_args("Imp") {
                steps.push(Argument::Evidence(arg, required.clone()));
                p = rest.clone();
            } else {
                return Err(error(arg, format!("{name} takes no further arguments")));
            }
        }
        Ok(Some(Application {
            head,
            steps,
            result: p,
        }))
    }

    /// Preserve structural calls for the smaller-field check. When a
    /// pattern opens the result of an imported returning law, preserve
    /// its identity for trace matching as well. Only the verifier knows
    /// which of these laws is an actual runtime contract.
    pub(crate) fn binding_call(
        &self,
        e: &Expr,
        expected: &Term,
        unpack: bool,
        hint: &mut crate::language::Hint,
    ) -> Result<Option<(Invocation, bool)>> {
        if let Expr::Paren(p) = e {
            return self.binding_call(&p.expr, expected, unpack, hint);
        }
        let Expr::Call(c) = e else { return Ok(None) };
        let key = call_path(c)?;
        if self.facts.contains(&path(key)?) {
            return Ok(None);
        }
        let Some(id) = self.rule_id(key)? else {
            return Ok(None);
        };
        let law = if self.structural(&id) {
            self.laws
                .iter()
                .find(|l| l.id == id)
                .ok_or("missing induction declaration")?
        } else if let Some(law) = self
            .imports
            .iter()
            .find(|l| l.id == id && l.result.is_some())
        {
            law
        } else {
            return Ok(None);
        };
        // A single name keeps the entire package. Route it through
        // the same local proof as a package-valued expression.
        if law.result.is_some() && !unpack {
            return Ok(None);
        }
        crate::language::logic::evidence_attributes(e)?;
        let root = Frame {
            name: None,
            values: self.scope.clone(),
            names: Default::default(),
            path: vec![],
        };
        let app = self
            .application(&root, c, Some(expected))?
            .ok_or("missing proof application")?;
        if app.result != *expected {
            let what = if self.structural(&id) {
                "recursive"
            } else {
                "imported"
            };
            return Err(error(
                e,
                format!("{what} binding has a different result type"),
            ));
        }
        Ok(Some((app.invoke(self, c, hint)?, law.result.is_some())))
    }

    pub(crate) fn proof_type(&self, e: &Expr) -> Result<Option<Term>> {
        let root = Frame {
            name: None,
            values: self.scope.clone(),
            names: Default::default(),
            path: vec![],
        };
        self.synthesize(&root, e)
    }

    /// No search. Unknown subexpressions can still be checked at a fixed
    /// expected type. A named mathematical value never supplies evidence.
    pub(super) fn synthesize(&self, f: &Frame<'_>, e: &Expr) -> Result<Option<Term>> {
        self.proposition_at(f, e, None)
    }

    /// A type constraint for an already selected source expression. A
    /// probe neither emits a step nor investigates proofs of the target.
    pub(super) fn proposition_at(
        &self,
        f: &Frame<'_>,
        e: &Expr,
        expected: Option<&Term>,
    ) -> Result<Option<Term>> {
        if !self.quoted
            && let std::borrow::Cow::Owned(expanded) = self.expand(f, e)?
        {
            return self.proposition_at(f, &expanded, expected);
        }
        let ty = match e {
            Expr::Paren(p) => return self.proposition_at(f, &p.expr, expected),
            Expr::Macro(m) if m.mac.path.is_ident("proof") => {
                Some(super::super::inline::proposition(&f.values, &m.mac)?)
            }
            Expr::Macro(m) if m.mac.path.is_ident("calc") => {
                Some(super::super::calculation::Chain::read(&f.values, &m.mac)?.goal)
            }
            Expr::Path(p) if p.qself.is_none() => {
                self.reference(f, &p.path, None, false)?.map(|(_, p)| p)
            }
            Expr::Tuple(t) if t.elems.len() == 2 => self
                .synthesize(f, &t.elems[0])?
                .zip(self.synthesize(f, &t.elems[1])?)
                .map(|(a, b)| Term::and(a, b)),
            Expr::Call(c) if matches!(&*c.func,Expr::Path(p) if p.qself.is_none()) => {
                let id = path(call_path(c)?)?;
                let args = c.args.iter().collect::<Vec<_>>();
                let sub = |e| self.synthesize(f, e);
                match (id.as_str(), args.as_slice()) {
                    ("auto", []) => None,
                    ("unfold", [h]) if !self.quoted => sub(h)?
                        .as_ref()
                        .map(|p| self.expanded(f, p).map_err(|msg| error(c, msg)))
                        .transpose()?,
                    ("fold", [_]) if !self.quoted => expected.cloned(),
                    ("hole", [p]) => Some(f.values.prop(p)?),
                    ("Eq.refl", [x]) => {
                        let (a, x) = f.values.value(x, None)?;
                        Some(Term::eq(a, x.clone(), x))
                    }
                    ("Eq.symm", [h]) => {
                        let reverse = |p: &Term| {
                            let (t, x, y) = p.equation()?;
                            Ok::<_, String>(Term::eq(t.clone(), y.clone(), x.clone()))
                        };
                        let target = expected.map(reverse).transpose()?;
                        self.proposition_at(f, h, target.as_ref())?
                            .as_ref()
                            .map(reverse)
                            .transpose()?
                    }
                    ("Eq.trans", [a, b]) => {
                        if let (Some(x), Some(y)) = (sub(a)?, sub(b)?) {
                            let (t, x, _) = x.equation()?;
                            Some(Term::eq(t.clone(), x.clone(), y.equation()?.2.clone()))
                        } else {
                            None
                        }
                    }
                    ("Eq.congr", [a, b]) => {
                        if let (Some(funcs), Some(args)) = (sub(a)?, sub(b)?) {
                            let (Ty::Arrow(_, ty), g, h) = funcs.equation()? else {
                                return Err(error(a, "expected equality of functions"));
                            };
                            let (_, x, y) = args.equation()?;
                            Some(Term::eq(
                                *ty.clone(),
                                g.clone().app(x.clone()),
                                h.clone().app(y.clone()),
                            ))
                        } else {
                            None
                        }
                    }
                    ("modus_ponens", [h, _]) => sub(h)?
                        .map(|p| p.binary_args("Imp").map(|(_, _, q)| q.clone()))
                        .transpose()?,
                    ("transport", [h, _]) => sub(h)?
                        .map(|p| p.equation().map(|(_, q, _)| q.clone()))
                        .transpose()?,
                    ("specialize", [h, xs @ ..]) => {
                        if let Some(p) = sub(h)? {
                            let values = xs
                                .iter()
                                .map(|x| f.values.value(x, None).map(|v| v.1))
                                .collect::<Result<Vec<_>>>()?;
                            Some(p.specialize(&values)?)
                        } else {
                            None
                        }
                    }
                    ("Exists.intro" | "change", [p, _, _]) | ("Exists.elim", [_, _, p]) => {
                        Some(f.values.prop(p)?)
                    }
                    ("And.intro", [a, b]) => sub(a)?.zip(sub(b)?).map(|(x, y)| Term::and(x, y)),
                    ("And.left" | "And.right", [h]) => {
                        if let Some(p) = sub(h)? {
                            let (_, a, b) = p.binary_args("And")?;
                            Some(if id == "And.left" { a } else { b }.clone())
                        } else {
                            None
                        }
                    }
                    _ => self.application(f, c, expected)?.map(|a| a.result),
                }
            }
            _ => None,
        };
        Ok(ty)
    }
}

impl<'a> Parser<'_, 'a> {
    pub(super) fn application(
        &mut self,
        f: &Frame<'a>,
        c: &ExprCall,
        preferred: Option<String>,
        goal: Option<&Term>,
    ) -> Result<String> {
        let name = path(call_path(c)?)?;
        let app = self.ctx.application(f, c, goal)?.ok_or_else(|| {
            error(
                c,
                format!("unknown evidence operation or wrong arity {name}"),
            )
        })?;
        if !self.ctx.quoted
            && let Head::Rule(id, _) = &app.head
            && self.ctx.structural(id)
        {
            let returns = self
                .ctx
                .laws
                .iter()
                .find(|d| d.id == *id)
                .is_some_and(|d| d.result.is_some());
            let at = crate::language::logic::site(c);
            let output = if returns {
                let (ty, body) = app.result.bind("Exists")?;
                (Some(ty.clone()), body.clone())
            } else {
                (None, app.result.clone())
            };
            let sub = super::super::inline::abstracted(
                self.ctx,
                &f.values,
                &f.path,
                at,
                output,
                |child| {
                    let mut hint = crate::language::Hint::default();
                    let invoke = app.invoke(child, c, &mut hint)?;
                    // The call result is private to this block. If it is a
                    // package, return its freshly bound witness with its proof.
                    let fact = "`induction";
                    let end = crate::language::Code::Ret(
                        at,
                        returns.then_some(Term::Var(0)),
                        crate::language::Hint::projection(fact, &[]),
                    );
                    Ok(
                        crate::language::Code::Invoke(at, fact.into(), invoke, hint, Box::new(end))
                            .attach(),
                    )
                },
            )?;
            return Ok(self.use_block(f, sub, preferred));
        }
        let count = app.steps.len();
        let mut h = self.emit(
            f,
            if count == 0 { preferred.clone() } else { None },
            app.head,
            vec![],
        );
        for (i, arg) in app.steps.into_iter().enumerate() {
            let label = if i + 1 == count {
                preferred.clone()
            } else {
                None
            };
            h = match arg {
                Argument::Values(xs) => self.emit(f, label, Head::Specialize(xs), vec![h]),
                Argument::Evidence(arg, required) => {
                    let proof = self.check(f, arg, None, Some(&required))?;
                    self.emit(f, label, Head::ModusPonens, vec![h, proof])
                }
            }
        }
        Ok(h)
    }
}
