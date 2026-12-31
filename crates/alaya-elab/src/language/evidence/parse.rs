mod application;
mod binders;
mod computation;
mod congruence;
mod methods;
mod placement;
mod spatial;
mod targets;

use super::{Binder, Binding, Context, Head, Names, Parameter, ProofExpr};
use crate::language::{
    Site, Subproof,
    logic::{Scope, error, path, plain, site},
};
use crate::{Direction, Edge, Result, Term};
use std::collections::BTreeMap;
use syn::{Expr, ExprCall, Lit, Pat, Path, Stmt};

#[derive(Clone)]
struct Frame<'a> {
    name: Option<String>,
    values: Scope<'a>,
    names: Names,
    path: Vec<(String, Parameter)>,
}

struct Parser<'p, 'a> {
    ctx: &'p Context<'a>,
    frames: BTreeMap<Option<String>, Frame<'a>>,
    proof: ProofExpr,
    blocks: Vec<Subproof>,
    holes: Vec<Site>,
    shared: BTreeMap<String, String>,
}

fn ident(x: &Expr) -> Result<String> {
    if let Expr::Path(p) = x
        && p.qself.is_none()
        && let Some(name) = p.path.get_ident()
    {
        return Ok(name.to_string());
    }
    Err(error(x, "expected a local name"))
}

fn atom(x: &Expr) -> Result<String> {
    match x {
        Expr::Lit(l) => {
            if let Lit::Str(s) = &l.lit {
                return Ok(s.value());
            }
        }
        Expr::Path(p)
            if p.qself.is_none() && p.path.segments.iter().all(|s| s.arguments.is_empty()) =>
        {
            return path(&p.path);
        }
        _ => {}
    }
    Err(error(x, "expected a registered symbol"))
}

fn number(x: &Expr) -> Result<usize> {
    if let Expr::Lit(l) = x
        && let Lit::Int(n) = &l.lit
        && n.suffix().is_empty()
    {
        return n.base10_parse().map_err(crate::language::lower::message);
    }
    Err(error(x, "expected a natural number"))
}

fn call_path(c: &ExprCall) -> Result<&Path> {
    if let Expr::Path(p) = c.func.as_ref()
        && p.qself.is_none()
    {
        return Ok(&p.path);
    }
    Err(error(c, "expected a proof constructor"))
}

fn edges(x: &Expr) -> Result<Vec<Edge>> {
    let Expr::Array(a) = x else {
        return Err(error(x, "expected an application path"));
    };
    a.elems
        .iter()
        .map(|e| match ident(e)?.as_str() {
            "function" => Ok(Edge::Fn),
            "argument" => Ok(Edge::Arg),
            _ => Err(error(e, "expected function or argument")),
        })
        .collect()
}

pub(super) use congruence::Reasons;

pub(super) enum Evidence<'e> {
    Expression(&'e Expr),
    By(&'e Reasons),
}

pub(super) fn parse(
    ctx: &Context<'_>,
    names: Names,
    evidence: Evidence<'_>,
    expected: Option<&Term>,
) -> Result<(ProofExpr, Vec<Subproof>, Vec<Site>)> {
    match evidence {
        Evidence::Expression(e) if ctx.quoted => crate::language::logic::unannotated(e)?,
        Evidence::Expression(e) => crate::language::logic::evidence_attributes(e)?,
        Evidence::By(reasons) => {
            for reason in reasons {
                crate::language::logic::evidence_attributes(reason)?;
            }
        }
    }
    let (mut p, root) = parser(ctx, names);
    p.proof.result = match evidence {
        Evidence::Expression(e) => p.check(&root, e, None, expected)?,
        Evidence::By(reasons) => {
            let prop = expected.ok_or("missing calculation target")?;
            let reason = reasons.first().ok_or("missing calculation evidence")?;
            let proof = if let Ok((_, left, right)) = prop.equation()
                && !ctx.facts.agrees(root.values.vars.len(), 0, left, right)?
            {
                p.lift_equalities(&root, reasons, congruence::Mode::By, prop, None)?
            } else {
                if reasons.len() != 1 {
                    return Err(error(
                        reason,
                        "only a changed equality takes multiple reasons",
                    ));
                }
                p.check(&root, reason, None, expected)?
            };
            if !p.holes.is_empty() {
                return Err(error(
                    reason,
                    "by requires explicit evidence. Use => for a proof hole",
                ));
            }
            proof
        }
    };
    Ok((p.proof, p.blocks, p.holes))
}

fn parser<'p, 'a>(ctx: &'p Context<'a>, names: Names) -> (Parser<'p, 'a>, Frame<'a>) {
    let root = Frame {
        name: None,
        values: ctx.scope.clone(),
        names,
        path: vec![],
    };
    let p = Parser {
        ctx,
        frames: BTreeMap::from([(None, root.clone())]),
        proof: ProofExpr::default(),
        blocks: vec![],
        holes: vec![],
        shared: BTreeMap::new(),
    };
    (p, root)
}

impl<'a> Parser<'_, 'a> {
    fn bind(&mut self, parent: &Frame<'a>, name: String, param: Parameter) -> Result<Frame<'a>> {
        if name.starts_with("_scope")
            || self.frames.contains_key(&Some(name.clone()))
            || self.shared.contains_key(&name)
            || parent.names.facts.contains(&name)
            || self.ctx.local_function(&name)
            || (!self.ctx.quoted && parent.values.has_value(&name))
            || self.ctx.facts.contains(&name)
        {
            return Err(format!("duplicate proof binder {name}"));
        }
        // Sibling closures have independent lexical scopes. Use fresh
        // labels in the flat proof while preserving source lookup.
        let label = if self.proof.binders.iter().any(|b| b.0 == name) {
            format!("_scope{}", self.proof.binders.len())
        } else {
            name.clone()
        };
        let mut f = parent.clone();
        f.path.push((name.clone(), param.clone()));
        f.name = Some(label.clone());
        f.names = parent.names.extend(name.clone(), &param);
        if let Parameter::Arbitrary(ty) = &param {
            f.values.push(name.clone(), ty.clone())?;
        }
        self.frames.insert(Some(name), f.clone());
        self.proof
            .binders
            .push(Binder(label, parent.name.clone(), param));
        Ok(f)
    }

    fn emit(&mut self, f: &Frame<'a>, name: Option<String>, op: Head, args: Vec<String>) -> String {
        let id = name
            .filter(|n| !self.proof.lets.iter().any(|p| &p.0 == n))
            .unwrap_or_else(|| format!("_step{}", self.proof.lets.len()));
        self.proof
            .lets
            .push(Binding(id.clone(), f.name.clone(), op, args));
        id
    }

    fn within<'x>(&self, f: &Frame<'a>, e: &'x Expr) -> Result<(Frame<'a>, &'x Expr)> {
        if let Expr::Call(c) = e
            && call_path(c)?.is_ident("within")
        {
            let [s, b] = c.args.iter().collect::<Vec<_>>()[..] else {
                return Err(error(e, "expected within(context, expression)"));
            };
            let key = ident(s)?;
            let frame = self
                .frames
                .get(&Some(key.clone()))
                .ok_or_else(|| error(s, format!("unknown proof context {key}")))?;
            return Ok((frame.clone(), b));
        }
        Ok((f.clone(), e))
    }

    fn block(
        &mut self,
        f: &Frame<'a>,
        b: &syn::Block,
        preferred: Option<String>,
    ) -> Result<String> {
        let Some((Stmt::Expr(last, None), lets)) = b.stmts.split_last() else {
            return Err(error(b, "a proof block needs a final evidence expression"));
        };
        let outer = self.shared.clone();
        let frames = self.frames.clone();
        for s in lets {
            let Stmt::Local(l) = s else {
                return Err(error(s, "expected a local proof binding"));
            };
            let name = plain(&l.pat)?;
            if self.shared.contains_key(&name)
                || self.frames.contains_key(&Some(name.clone()))
                || self.ctx.facts.contains(&name)
                || f.names.facts.contains(&name)
                || self.ctx.local_function(&name)
                || (!self.ctx.quoted && f.values.has_value(&name))
                || name.starts_with("_step")
            {
                return Err(error(l, format!("duplicate or reserved proof name {name}")));
            }
            let init = l.init.as_ref().ok_or_else(|| error(l, "missing proof"))?;
            if init.diverge.is_some() || !l.attrs.is_empty() {
                return Err(error(l, "unexpected proof binding modifier"));
            }
            let (frame, x) = self.within(f, &init.expr)?;
            if let Expr::Call(c) = x {
                let path = call_path(c)?;
                match (
                    crate::language::logic::path(path)?.as_str(),
                    c.args.iter().collect::<Vec<_>>().as_slice(),
                ) {
                    ("arbitrary", []) => {
                        let ts = frame.values.type_args(path)?;
                        let [t] = ts.as_slice() else {
                            return Err(error(c, "expected arbitrary::<T>()"));
                        };
                        self.bind(&frame, name, Parameter::Arbitrary(t.clone()))?;
                        continue;
                    }
                    ("assume", [p]) if path.is_ident("assume") => {
                        self.bind(&frame, name, Parameter::Assume(frame.values.prop(p)?))?;
                        continue;
                    }
                    _ => {}
                }
            }
            let id = self.expr(&frame, x, Some(name.clone()))?;
            self.shared.insert(name, id);
        }
        let result = self.expr(f, last, preferred)?;
        self.shared = outer;
        self.frames = frames;
        Ok(result)
    }

    // Pure assumptions survive intervening binders. A shared step is
    // located at its original frame, so crossing each edge requires a
    // real Alaya weakening inference. Siblings have no such path.
    fn weakened(&mut self, f: &Frame<'a>, step: String) -> Result<String> {
        let source = &self
            .proof
            .lets
            .iter()
            .find(|l| l.0 == step)
            .ok_or("missing shared proof")?
            .1;
        let mut current = f;
        let mut descent = vec![];
        while &current.name != source {
            let label = current
                .name
                .as_ref()
                .ok_or("scope: shared proof is not in an ancestor")?;
            descent.push(current.clone());
            let parent = &self
                .proof
                .binders
                .iter()
                .find(|b| &b.0 == label)
                .ok_or("missing proof binder")?
                .1;
            current = self
                .frames
                .values()
                .find(|g| &g.name == parent)
                .ok_or("missing outer context")?;
        }
        Ok(descent
            .into_iter()
            .rev()
            .fold(step, |h, g| self.emit(&g, None, Head::Lift, vec![h])))
    }

    fn use_block(&mut self, f: &Frame<'a>, sub: Subproof, preferred: Option<String>) -> String {
        let id = sub.1.id.clone();
        let n = sub.1.args.len();
        let count = sub.1.requires.len();
        self.blocks.push(sub);
        let mut h = self.emit(
            f,
            if n + count == 0 {
                preferred.clone()
            } else {
                None
            },
            Head::LocalFact(id),
            vec![],
        );
        if n != 0 {
            let args = (0..n).rev().map(Term::Var).collect();
            h = self.emit(
                f,
                if count == 0 { preferred.clone() } else { None },
                Head::Specialize(args),
                vec![h],
            );
        }
        for i in (0..count).rev() {
            let arg = self.emit(f, None, Head::Premise(i), vec![]);
            h = self.emit(
                f,
                if i == 0 { preferred.clone() } else { None },
                Head::ModusPonens,
                vec![h, arg],
            );
        }
        h
    }

    fn check(
        &mut self,
        f: &Frame<'a>,
        e: &Expr,
        preferred: Option<String>,
        expected: Option<&Term>,
    ) -> Result<String> {
        if !self.ctx.quoted
            && let Some(goal) = expected
            && (matches!(e, Expr::Infer(_))
                || matches!(e, Expr::Call(c)
                if c.args.is_empty() && call_path(c)?.is_ident("auto")))
        {
            self.holes.push(site(e));
            return Ok(self.emit(f, preferred, Head::Hole(Some(goal.clone())), vec![]));
        }
        if !self.ctx.quoted {
            if let std::borrow::Cow::Owned(expanded) = self.ctx.expand(f, e)? {
                return self.check(f, &expanded, preferred, expected);
            }
            match e {
                Expr::Paren(p) => return self.check(f, &p.expr, preferred, expected),
                // Keep ordinary proof blocks as independently replaceable subproofs.
                // A conjunction pair needs both expected conjuncts even when
                // rustfmt wraps the expression in a closure body with braces.
                Expr::Block(b)
                    if let Some(inner) = crate::logic::single_expression(b)
                        && (matches!(inner, Expr::Closure(_))
                            || (matches!(inner, Expr::Tuple(pair) if pair.elems.len() == 2)
                                && expected.is_some_and(|t| t.binary_args("And").is_ok()))
                            || matches!(inner, Expr::Call(c) if matches!(&*c.func,
                                Expr::Path(p) if p.path.is_ident("fold") || p.path.is_ident("unfold"))))
                        && crate::logic::unannotated(inner).is_ok() =>
                {
                    return self.check(f, inner, preferred, expected);
                }
                Expr::Closure(c) => return self.closure(f, c, preferred, expected),
                Expr::MethodCall(m) if m.method == "rewrite" => {
                    return self.rewrite(f, m, expected, preferred);
                }
                Expr::Path(p) if p.qself.is_none() => {
                    let name = path(&p.path)?;
                    if !self.shared.contains_key(&name)
                        && !f.names.facts.contains(&name)
                        && let Some((head, _)) = self.ctx.reference(f, &p.path, expected, true)?
                    {
                        return Ok(self.emit(f, preferred, head, vec![]));
                    }
                }
                Expr::Tuple(pair) if pair.elems.len() == 2 => {
                    if let Some((_, p, q)) = expected.and_then(|t| t.binary_args("And").ok()) {
                        let left = self.check(f, &pair.elems[0], None, Some(p))?;
                        let right = self.check(f, &pair.elems[1], None, Some(q))?;
                        return Ok(self.emit(f, preferred, Head::Both, vec![left, right]));
                    }
                    if expected.is_none_or(|t| t.bind("Exists").is_err()) {
                        return Err(error(
                            e,
                            "a proof pair needs a conjunction or existential type",
                        ));
                    }
                    let sub = super::inline::expression(self.ctx, &f.values, &f.path, e, expected)?;
                    return Ok(self.use_block(f, sub, preferred));
                }
                Expr::Block(_) | Expr::Match(_) | Expr::If(_) => {
                    let sub = super::inline::expression(self.ctx, &f.values, &f.path, e, expected)?;
                    return Ok(self.use_block(f, sub, preferred));
                }
                Expr::Macro(m) if m.mac.path.is_ident("calc") => {
                    let sub = super::inline::expression(self.ctx, &f.values, &f.path, e, expected)?;
                    return Ok(self.use_block(f, sub, preferred));
                }
                Expr::Call(c) => return self.call(f, c, preferred, expected),
                _ => {}
            }
        }
        self.expr(f, e, preferred)
    }

    fn expr(&mut self, f: &Frame<'a>, e: &Expr, preferred: Option<String>) -> Result<String> {
        let head = match e {
            Expr::Paren(p) => return self.expr(f, &p.expr, preferred),
            Expr::Block(b) if b.label.is_none() => return self.block(f, &b.block, preferred),
            Expr::Path(_) => {
                let name = ident(e)?;
                if let Some(step) = self.shared.get(&name) {
                    return self.weakened(f, step.clone());
                }
                if let Some(i) = f.names.facts.iter().position(|n| n == &name) {
                    Head::Premise(i)
                } else if self.ctx.facts.contains(&name) {
                    Head::LocalFact(name)
                } else {
                    return Err(error(e, format!("scope: unknown local evidence {name}")));
                }
            }
            Expr::Macro(m) if m.mac.path.is_ident("proof") => {
                let sub = super::inline::lower(self.ctx, &f.values, &f.path, &m.mac)?;
                return Ok(self.use_block(f, sub, preferred));
            }
            Expr::Infer(_) => {
                self.holes.push(site(e));
                Head::Hole(None)
            }
            Expr::Call(c) => return self.call(f, c, preferred, None),
            _ => return Err(error(e, "expected a proof expression")),
        };
        Ok(self.emit(f, preferred, head, vec![]))
    }

    fn abstraction(
        &mut self,
        f: &Frame<'a>,
        p: Option<&Expr>,
        e: &Expr,
        body: Option<&Term>,
    ) -> Result<String> {
        let Expr::Closure(c) = e else {
            return Err(error(e, "expected a proof closure"));
        };
        if c.inputs.len() != 1 || !binders::ordinary(c) {
            return Err(error(c, "expected one proof binder"));
        }
        let (name, param) = if let Some(p) = p {
            (plain(&c.inputs[0])?, Parameter::Assume(f.values.prop(p)?))
        } else {
            let Pat::Type(b) = &c.inputs[0] else {
                return Err(error(c, "annotate the introduced variable"));
            };
            (plain(&b.pat)?, Parameter::Arbitrary(f.values.ty(&b.ty)?))
        };
        let old = self.frames.clone();
        let sub = self.bind(f, name, param)?;
        let id = self.check(&sub, &c.body, None, body)?;
        self.frames = old;
        Ok(id)
    }

    fn call(
        &mut self,
        f: &Frame<'a>,
        c: &ExprCall,
        preferred: Option<String>,
        expected: Option<&Term>,
    ) -> Result<String> {
        let name = call_path(c)?;
        let id = path(name)?;
        let args = c.args.iter().collect::<Vec<_>>();
        if id != "rule" && id != "instantiate" && !f.values.type_args(name)?.is_empty() {
            return self.application(f, c, preferred, expected);
        }
        let val = |x: &Expr| f.values.value(x, None).map(|v| v.1);
        let prop = |x: &Expr| f.values.prop(x);
        let terms = |xs: &[&Expr]| xs.iter().map(|x| val(x)).collect::<Result<Vec<Term>>>();
        let (op, children) = match (id.as_str(), args.as_slice()) {
            ("within", [s, b]) => {
                let key = ident(s)?;
                let frame = self
                    .frames
                    .get(&Some(key.clone()))
                    .ok_or_else(|| error(s, format!("unknown proof context {key}")))?
                    .clone();
                return self.expr(&frame, b, preferred);
            }
            ("auto", []) if !self.ctx.quoted => (Head::Hole(None), vec![]),
            ("hole", [p]) => (Head::Hole(Some(prop(p)?)), vec![]),
            ("premise", [i]) => (Head::Premise(number(i)?), vec![]),
            ("rule", [x]) => (Head::Rule(atom(x)?, f.values.type_args(name)?), vec![]),
            ("instantiate", [x, rest @ ..]) => {
                let lemma = self.emit(
                    f,
                    None,
                    Head::Rule(atom(x)?, f.values.type_args(name)?),
                    vec![],
                );
                return Ok(self.emit(f, preferred, Head::Specialize(terms(rest)?), vec![lemma]));
            }
            ("imply", [p, b]) => {
                let body = expected
                    .and_then(|q| q.binary_args("Imp").ok())
                    .map(|(_, _, q)| q);
                let arg = self.abstraction(f, Some(p), b, body)?;
                return Ok(self.emit(f, preferred, Head::Introduce, vec![arg]));
            }
            ("forall" | "funext", [b]) if matches!(b, Expr::Closure(_)) => {
                let body = if id == "forall" {
                    expected
                        .and_then(|q| q.bind("Forall").ok())
                        .map(|(_, p)| p.clone())
                } else if let Some((crate::Ty::Arrow(_, t), Term::Lam(_, x), Term::Lam(_, y))) =
                    expected.and_then(|q| q.equation().ok())
                {
                    Some(Term::eq(*t.clone(), *x.clone(), *y.clone()))
                } else {
                    None
                };
                let arg = self.abstraction(f, None, b, body.as_ref())?;
                return Ok(self.emit(
                    f,
                    preferred,
                    if id == "forall" {
                        Head::Introduce
                    } else {
                        Head::Funext
                    },
                    vec![arg],
                ));
            }
            ("weaken", [h]) => (Head::Lift, vec![*h]),
            ("intro", [h]) => (Head::Introduce, vec![*h]),
            ("specialize", [h, xs @ ..]) => (Head::Specialize(terms(xs)?), vec![*h]),
            ("modus_ponens", [a, b]) => (Head::ModusPonens, vec![*a, *b]),
            ("And.intro", [a, b]) => (Head::Both, vec![*a, *b]),
            ("And.left", [h]) => (Head::Left, vec![*h]),
            ("And.right", [h]) => (Head::Right, vec![*h]),
            ("Exists.intro", [p, x, h]) => (Head::Witness(prop(p)?, val(x)?), vec![*h]),
            ("Exists.elim", [a, b, p]) => (Head::Eliminate(prop(p)?), vec![*a, *b]),
            ("Eq.refl", [x]) => (Head::Refl(val(x)?), vec![]),
            ("Eq.compute", []) if !self.ctx.quoted => {
                let goal =
                    expected.ok_or_else(|| error(c, "Eq::compute needs an expected equality"))?;
                let (_, left, right) = goal.equation()?;
                let (result, node) = self.compute(f, left).map_err(|msg| error(c, msg))?;
                if !self
                    .ctx
                    .facts
                    .agrees(f.values.vars.len(), 0, &result, &right.normal()?)?
                {
                    return Err(error(
                        c,
                        "the constructor equation does not give this result",
                    ));
                }
                return Ok(self.emit(
                    f,
                    preferred,
                    Head::Change(goal.clone(), crate::BETA_FUEL),
                    vec![node],
                ));
            }
            ("Eq.beta", [] | [_]) if !self.ctx.quoted => {
                // Pure definitional equality. Alaya must normalize both
                // propositions to the same term within the given budget.
                let goal =
                    expected.ok_or_else(|| error(c, "Eq::beta needs an expected equality"))?;
                let (_, left, _) = goal
                    .equation()
                    .map_err(|_| error(c, "Eq::beta needs an expected equality"))?;
                let fuel = args.first().map(|n| number(n)).transpose()?.unwrap_or(4096);
                let refl = self.emit(f, None, Head::Refl(left.clone()), vec![]);
                return Ok(self.emit(f, preferred, Head::Change(goal.clone(), fuel), vec![refl]));
            }
            ("Eq.symm", [h]) => (Head::Symm, vec![*h]),
            ("Eq.trans", [a, b]) => (Head::Trans, vec![*a, *b]),
            ("Eq.congr", [a, b]) => (Head::Congr, vec![*a, *b]),
            ("Eq.lift", _) if !self.ctx.quoted => {
                let goal = expected
                    .filter(|p| p.equation().is_ok())
                    .ok_or_else(|| error(c, "Eq::lift needs an expected equality"))?;
                if c.args.is_empty() {
                    return Err(error(c, "Eq::lift needs at least one equality proof"));
                }
                return self.lift_equalities(f, &c.args, congruence::Mode::Lift, goal, preferred);
            }
            ("funext", [h]) => (Head::Funext, vec![*h]),
            ("rewrite", [h, d, loc, x, y]) => {
                let dir = match ident(d)?.as_str() {
                    "forward" => Direction::Forward,
                    "backward" => Direction::Backward,
                    _ => return Err(error(d, "expected forward or backward")),
                };
                (Head::Rewrite(dir, edges(loc)?, val(x)?, val(y)?), vec![*h])
            }
            ("transport", [a, b]) => (Head::Transport, vec![*a, *b]),
            ("change", [p, h, n]) => (Head::Change(prop(p)?, number(n)?), vec![*h]),
            ("normalize", [h, n]) => (Head::Normalize(number(n)?), vec![*h]),
            ("unfold", [h]) if !self.ctx.quoted => {
                let known = self
                    .ctx
                    .synthesize(f, h)?
                    .ok_or_else(|| error(h, "unfold needs evidence of a defined proposition"))?;
                let (_, eq) = self.compute(f, &known).map_err(|msg| error(c, msg))?;
                let reverse = self.emit(f, None, Head::Symm, vec![eq]);
                let proof = self.check(f, h, None, Some(&known))?;
                let proof = self.convert(f, known.normal()?, proof);
                return Ok(self.emit(f, preferred, Head::Transport, vec![reverse, proof]));
            }
            ("fold", [h]) if !self.ctx.quoted => {
                let goal = expected.ok_or_else(|| error(c, "fold needs a defined target"))?;
                let (body, eq) = self.compute(f, goal).map_err(|msg| error(c, msg))?;
                let proof = self.check(f, h, None, Some(&body))?;
                let proof = self.convert(f, body, proof);
                return Ok(self.emit(f, preferred, Head::Transport, vec![eq, proof]));
            }
            ("unfold", [Expr::Path(x), h]) if !self.ctx.quoted && x.qself.is_none() => {
                let goal =
                    expected.ok_or_else(|| error(c, "unfold needs an expected proposition"))?;
                let id = f.values.constant_id(&x.path)?;
                (Head::Unfold(id, goal.clone()), vec![*h])
            }
            ("unfold", [x, p, h]) => (Head::Unfold(atom(x)?, prop(p)?), vec![*h]),
            _ => return self.application(f, c, preferred, expected),
        };
        // An explicit scope edge in the complete evidence syntax
        // must keep its stated child, even for an invalid edge.
        let explicit = matches!(op, Head::Lift | Head::Introduce | Head::Funext);
        let expected = self.targets(f, &op, &children, expected);
        let values = children
            .into_iter()
            .enumerate()
            .map(|(i, x)| {
                if explicit
                    && let Ok(key) = ident(x)
                    && let Some(step) = self.shared.get(&key)
                {
                    return Ok(step.clone());
                }
                self.check(f, x, None, expected.get(i).and_then(Option::as_ref))
            })
            .collect::<Result<_>>()?;
        if matches!(op, Head::Hole(_)) {
            self.holes.push(site(c));
        }
        Ok(self.emit(f, preferred, op, values))
    }
}
