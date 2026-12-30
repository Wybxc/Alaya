//! A binding uses the type of its right hand side. Only a pair
//! pattern eliminates an existential, even if it came from a call.
use crate::language::{
    Code, Hint, Site,
    calls::Context,
    logic::{error, plain, site, unannotated_pat},
    statements::selected,
};
use crate::{Result, Term, Ty};
use std::borrow::Cow;
use syn::{Expr, Local, Pat, Stmt};

/// An already resolved abbreviation contains no unresolved source
/// names, proof hints or call premises. Its expression can mention
/// earlier abbreviations and any term in its original lexical scope.
pub(crate) struct Abbreviation {
    site: Site,
    pub name: String,
    pub ty: Ty,
    pub value: Term,
}

impl Abbreviation {
    pub(crate) fn enter(
        &self,
        ctx: &mut Context<'_>,
        fields: usize,
        earlier: usize,
    ) -> Result<(Site, Term)> {
        let value = if fields == 0 {
            self.value.clone()
        } else {
            crate::language::logic::reindex(&self.value, earlier, &|i, _| {
                i.checked_add(fields)
                    .ok_or_else(|| "field index overflow".into())
            })?
        };
        let depth = ctx.scope.vars.len();
        ctx.push_value(self.name.clone(), self.ty.clone())?;
        ctx.facts.abbreviate(depth, value.clone());
        Ok((self.site, value))
    }
}

pub(crate) enum Binding<'a> {
    Value(Abbreviation),
    Evidence(&'a Pat, Term, Cow<'a, Expr>),
}

impl Context<'_> {
    /// A single range in a recursive call stands for the unchanged
    /// mathematical parameters at those declared positions. It cannot
    /// hide the decreasing field or introduce evidence arguments.
    pub(crate) fn forward<'e>(&self, e: &'e Expr) -> Result<Cow<'e, Expr>> {
        let Expr::Call(c) = e else {
            return Ok(Cow::Borrowed(e));
        };
        let dots = c
            .args
            .iter()
            .enumerate()
            .filter_map(|(i, a)| match a {
                Expr::Range(r) if r.start.is_none() && r.end.is_none() => Some((i, a)),
                _ => None,
            })
            .collect::<Vec<_>>();
        if dots.is_empty() {
            return Ok(Cow::Borrowed(e));
        }
        let [(position, marker)] = dots.as_slice() else {
            return Err(error(c, "use one forwarding range"));
        };
        let Expr::Path(path) = c.func.as_ref() else {
            return Err(error(c, "forward in a recursive call"));
        };
        let name = crate::language::logic::path(&path.path)?;
        let law = self
            .rule_id(&path.path)?
            .filter(|id| self.structural(id))
            .and_then(|id| self.laws.iter().find(|d| d.id == id))
            .ok_or_else(|| error(c, "only a recursive call can forward parameters"))?;
        if path.qself.is_some() || self.facts.contains(&name) {
            return Err(error(c, "only a recursive call can forward parameters"));
        }
        let key = law
            .decreases
            .ok_or_else(|| error(c, "forwarding needs structural recursion"))?;
        let n = c.args.len().saturating_sub(law.requires.len());
        if n > law.args.len() || *position >= n {
            return Err(error(
                marker,
                "forward only unchanged mathematical arguments, supply every proof",
            ));
        }
        let end = position + (law.args.len() - n + 1);
        if (*position..end).contains(&key) {
            return Err(error(marker, "keep the decreasing argument outside .."));
        }
        crate::language::logic::unannotated(marker)?;
        let mut call = c.clone();
        call.args.clear();
        for (i, a) in c.args.iter().enumerate() {
            if i == *position {
                for (math, _) in &law.args[*position..end] {
                    call.args
                        .push(syn::parse_str(math).map_err(crate::language::lower::message)?);
                }
            } else {
                call.args.push(a.clone());
            }
        }
        Ok(Cow::Owned(Expr::Call(call)))
    }

    fn read_binding<'e>(&self, l: &'e Local) -> Result<Binding<'e>> {
        self.read_binding_in(l, &self.scope, |rhs| self.proof_type(rhs))
    }

    /// The same type-directed choice applies in a function, a subproof
    /// and a spatial closure, including under ordinary eigenvariables.
    pub(crate) fn read_binding_in<'e>(
        &self,
        l: &'e Local,
        scope: &crate::logic::Scope<'_>,
        infer: impl FnOnce(&Expr) -> Result<Option<Term>>,
    ) -> Result<Binding<'e>> {
        unannotated_pat(&l.pat)?;
        let init = l
            .init
            .as_ref()
            .ok_or_else(|| error(l, "a binding needs a result"))?;
        if init.diverge.is_some() {
            return Err(error(l, "let-else needs coverage"));
        }
        let forwarded = self.forward(&init.expr)?;
        let rhs = forwarded.as_ref();
        let loc = site(l);
        let (pattern, evidence, value) = match &l.pat {
            Pat::Type(t) => match scope.evidence_type(&t.ty)? {
                Some(p) => (t.pat.as_ref(), Some(p.proposition()), None),
                None => (t.pat.as_ref(), None, Some(scope.ty(&t.ty)?)),
            },
            pat => (pat, infer(rhs)?, None),
        };
        if let Some(p) = evidence {
            return Ok(Binding::Evidence(pattern, p, forwarded));
        }
        if value.is_none() && matches!(rhs, Expr::MethodCall(m) if m.method == "rewrite") {
            return Err(error(
                rhs,
                "give .rewrite an expected proposition with proof!(...)",
            ));
        }
        if value.is_none()
            && let Expr::Call(call) = rhs
            && let Expr::Path(p) = call.func.as_ref()
            && p.qself.is_none()
            && matches!(
                crate::language::logic::path(&p.path)?.as_str(),
                "Eq.beta" | "Eq.lift" | "Eq.compute"
            )
        {
            return Err(error(
                rhs,
                "give this binding an expected equality with proof!(...)",
            ));
        }
        if !l.attrs.is_empty() {
            return Err(error(l, "solver annotations require an evidence binding"));
        }
        if matches!(pattern, Pat::Tuple(_)) {
            return Err(error(pattern, "expected an existential package"));
        }
        let (ty, term) = scope.value(rhs, value.as_ref())?;
        Ok(Binding::Value(Abbreviation {
            site: loc,
            name: plain(pattern)?,
            ty,
            value: term,
        }))
    }

    /// Resolve each definition once, before constructor fields exist.
    /// A structural proof still matches its declared parameter. Only
    /// pure abbreviations may be placed inside the arms by lowering.
    pub(super) fn before_induction(&self, ss: &[Stmt], default: &Hint) -> Result<Code> {
        let Some((Stmt::Expr(Expr::Match(m), None), prefix)) = ss.split_last() else {
            return Err(error(
                ss.first().ok_or("missing structural match")?,
                "expected mathematical lets followed by the structural match",
            ));
        };
        let mut scope = self.clone();
        let mut defs = vec![];
        for s in prefix {
            let Stmt::Local(l) = s else {
                return Err(error(
                    s,
                    "only mathematical lets can precede structural induction",
                ));
            };
            let Binding::Value(value) = scope.read_binding(l)? else {
                return Err(error(l, "bind proof results inside the structural match"));
            };
            value.enter(&mut scope, 0, 0)?;
            defs.push(value);
        }
        let expected = self
            .laws
            .iter()
            .find(|l| l.id == self.current)
            .and_then(|l| l.args.get(l.decreases?))
            .ok_or("missing decreasing parameter")?;
        if !matches!(m.expr.as_ref(), Expr::Path(p) if p.qself.is_none() && p.path.is_ident(expected.0.as_str()))
        {
            return Err(error(
                &m.expr,
                "match the declared decreasing parameter directly",
            ));
        }
        self.by_value_with(m, default, &defs)
    }

    pub(super) fn binding(
        &self,
        l: &Local,
        tail: &[Stmt],
        end: Site,
        default: &Hint,
    ) -> Result<Code> {
        // Surface sugar for an introduction closure. The expected judgment
        // determines the interpretation of its binder, including ordinary
        // implication and universal introduction.
        if let Some(init) = &l.init
            && let Expr::Call(call) = &*init.expr
            && matches!(&*call.func, Expr::Path(p) if p.qself.is_none() && p.path.is_ident("intro"))
            && call.args.is_empty()
        {
            if init.diverge.is_some() || !call.attrs.is_empty() || !l.attrs.is_empty() {
                return Err(error(l, "unexpected introduction modifier"));
            }
            let pat = &l.pat;
            let closure: Expr = syn::parse_quote!(|#pat| { #(#tail)* });
            return self.result_expr(&closure, default);
        }
        let mut child = self.clone();
        let loc = site(l);
        let (pattern, p, forwarded) = match self.read_binding(l)? {
            Binding::Value(def) => {
                let (_, term) = def.enter(&mut child, 0, 0)?;
                let next = child.stmts(tail, end, default)?;
                return Ok(Code::Let(loc, term, Box::new(next)));
            }
            Binding::Evidence(pattern, p, rhs) => (pattern, p, rhs),
        };
        let rhs = forwarded.as_ref();
        let mut hint = selected(self, &l.attrs, default)?;
        if !hint.2.is_empty() {
            return Err(error(l, "a binding supplies its own evidence"));
        }
        let call = self.binding_call(rhs, &p, matches!(pattern, Pat::Tuple(_)), &mut hint)?;
        if call.is_none() {
            crate::language::evidence::add_at(&mut hint, self, rhs, Some(&p))?;
        }
        if let Pat::Tuple(t) = pattern
            && let Ok((ty, post)) = p.bind("Exists")
        {
            if t.elems.len() < 2 {
                return Err(error(t, "expected a witness and its evidence"));
            }
            let name = plain(&t.elems[0])?;
            child.push_value(name, ty.clone())?;
            let fields = t.elems.iter().skip(1).collect::<Vec<_>>();
            let parts = super::Pattern::bind(&mut child, &fields, post)?;
            let (fact, next) = parts.wrap(child.stmts(tail, end, default)?);
            return Ok(match call {
                Some((inv, true)) => Code::Invoke(loc, fact, inv, hint, Box::new(next)),
                Some((_, false)) => {
                    return Err(error(t, "bind a recursive proof before unpacking it"));
                }
                None => Code::Unpack(loc, fact, p, hint, Box::new(next)),
            });
        }
        let parts = super::Pattern::bind(&mut child, &[pattern], &p)?;
        let (name, next) = parts.wrap(child.stmts(tail, end, default)?);
        Ok(match call {
            Some((inv, false)) => Code::Invoke(loc, name, inv, hint, Box::new(next)),
            Some((_, true)) => {
                return Err(error(l, "internal: expected a package pattern"));
            }
            None => Code::Establish(loc, name, p, hint, Box::new(next)),
        })
    }
}
