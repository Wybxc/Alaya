use crate::{
    Code, Hint, Site,
    calls::{Call, Context},
    logic::{error, plain, site},
    lower::message,
};
use alaya::Result;
use syn::{Attribute, Block, Expr, Item, Macro, Pat, Stmt, Token, punctuated::Punctuated};

// Parse the policy before the expression. syn otherwise attaches a
// leading attribute to the left operand of a binary relation.
struct Line {
    attrs: Vec<Attribute>,
    relation: Expr,
}

impl syn::parse::Parse for Line {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        Ok(Self {
            attrs: input.call(Attribute::parse_outer)?,
            relation: input.parse()?,
        })
    }
}

pub(crate) fn selected(ctx: &Context<'_>, attrs: &[Attribute], default: &Hint) -> Result<Hint> {
    if attrs.is_empty() {
        Ok(default.clone())
    } else {
        let mut h = ctx.hint(attrs)?;
        if !attrs.iter().any(|a| a.path().is_ident("by")) {
            h.0 = default.0.clone()
        }
        if h.1.is_none() {
            h.1 = default.1.clone()
        }
        Ok(h)
    }
}

impl Context<'_> {
    pub fn block(&self, b: &Block, default: &Hint) -> Result<Code> {
        let end = b.brace_token.span.close().start();
        self.stmts(&b.stmts, (end.line, end.column + 1), default)
    }

    fn call_then(
        &self,
        names: (Option<String>, String),
        call: Call,
        hint: Hint,
        site: Site,
        continuation: (&[Stmt], Site, &Hint),
    ) -> Result<Code> {
        let mut child = self.clone();
        let (value, name) = names;
        if let Some(t) = call.result {
            child.scope.push(value.unwrap_or_else(|| name.clone()), t)?
        } else if value.is_some() {
            return Err("a pair binding requires a logical return value".into());
        }
        child.note(&name, call.post)?;
        let (tail, end, default) = continuation;
        let next = child.stmts(tail, end, default)?;
        Ok(Code::Invoke(
            site,
            name,
            call.invocation,
            hint,
            Box::new(next),
        ))
    }

    pub(crate) fn step(
        &self,
        m: &Macro,
        attrs: &[Attribute],
        tail: &[Stmt],
        end: Site,
        default: &Hint,
    ) -> Result<Code> {
        if m.path.is_ident("calc") {
            if !attrs.is_empty() || !tail.is_empty() {
                return Err(error(m, "calc must close a branch"));
            }
            let lines = m
                .parse_body_with(Punctuated::<Line, Token![;]>::parse_terminated)
                .map_err(message)?;
            let mut result = vec![];
            for line in lines {
                let e = &line.relation;
                let h = selected(self, &line.attrs, default)?;
                result.push((site(e), self.scope.prop(e)?, h));
            }
            return Ok(Code::Calc(site(m), result));
        }
        let xs = m
            .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
            .map_err(message)?
            .into_iter()
            .collect::<Vec<_>>();
        let mut hint = selected(self, attrs, default)?;
        let s = site(m);
        for e in &xs {
            crate::logic::unannotated(e)?;
        }
        if m.path.is_ident("by_contract") || m.path.is_ident("return_proof") {
            let [e] = xs.as_slice() else {
                return Err(error(m, "expected one proof expression"));
            };
            if !tail.is_empty() || !hint.2.is_empty() {
                return Err(error(m, "expected a single terminal proof"));
            }
            if m.path.is_ident("by_contract") {
                // The proof introduces its own telescope. Even arguments
                // with the same spelling are unavailable until then.
                let mut root = self.clone();
                root.explicit = false;
                root.scope.vars.clear();
                root.facts = Default::default();
                hint.add(&root, e)?;
                return Ok(Code::Contract(s, hint));
            }
            if self.result.is_none() {
                return Err(error(m, "return_proof requires a logical return type"));
            }
            hint.add(self, e)?;
            return Ok(Code::Conclude(s, hint));
        }
        let mut xs = xs.as_slice();
        if self.explicit && m.path.is_ident("assert") && (xs.len() != 2 || !hint.2.is_empty()) {
            return Err(error(m, "an assertion requires evidence or auto()"));
        }
        let has_evidence = (m.path.is_ident("assert") || m.path.is_ident("show")) && xs.len() == 2
            || m.path.is_ident("have") && xs.len() == 3
            || m.path.is_ident("exact") && xs.len() == 1;
        if has_evidence {
            if !hint.2.is_empty() {
                return Err(error(m, "duplicate evidence"));
            }
            let (expression, rest) = xs.split_last().ok_or("missing evidence")?;
            hint.add(self, expression)?;
            xs = rest;
        }
        if m.path.is_ident("exact") {
            if !has_evidence || !tail.is_empty() || self.result.is_some() {
                return Err(error(m, "exact!(proof) must finish a Unit proof"));
            }
            return Ok(Code::Ret(s, None, hint));
        }
        if m.path.is_ident("show") {
            let [p] = xs else {
                return Err(error(m, "show!(proposition)"));
            };
            if !tail.is_empty() || self.result.is_some() {
                return Err(error(m, "show must finish a Unit proof"));
            }
            let name = "$shown".to_owned();
            let final_step = if hint.2.is_empty() {
                vec![]
            } else {
                vec![crate::ProofExpr::local(name.clone())]
            };
            let ret = Code::Ret(
                s,
                None,
                Hint(
                    "auto".into(),
                    Some(crate::Access::Only(vec![name.clone()])),
                    final_step,
                    vec![],
                ),
            );
            return Ok(Code::Establish(
                s,
                name,
                self.scope.prop(p)?,
                hint,
                Box::new(ret),
            ));
        }
        let (name, p) = match xs {
            [p] if m.path.is_ident("assert") => (String::new(), p),
            [Expr::Path(n), p] if m.path.is_ident("have") => (
                n.path
                    .get_ident()
                    .ok_or_else(|| error(n, "expected fact name"))?
                    .to_string(),
                p,
            ),
            _ => {
                return Err(error(
                    m,
                    "expected have!(name, proposition) or assert!(proposition)",
                ));
            }
        };
        let mut child = self.clone();
        let prop = self.scope.prop(p)?;
        child.note(&name, prop.clone())?;
        let next = child.stmts(tail, end, default)?;
        Ok(Code::Establish(s, name, prop, hint, Box::new(next)))
    }

    pub fn stmts(&self, ss: &[Stmt], end: Site, default: &Hint) -> Result<Code> {
        if self.explicit {
            self.function_body(ss, end, default).map(Code::attach)
        } else {
            self.instruction(ss, end, default).map(Code::attach)
        }
    }

    fn instruction(&self, ss: &[Stmt], end: Site, default: &Hint) -> Result<Code> {
        let Some((s, tail)) = ss.split_first() else {
            return Ok(Code::Ret(end, None, default.clone()));
        };
        let loc = site(s);
        match s {
            Stmt::Local(l) => {
                crate::logic::unannotated_pat(&l.pat)?;
                let names = match &l.pat {
                    Pat::Wild(_) => (None, String::new()),
                    Pat::Tuple(t) if t.elems.len() == 2 => {
                        let value = plain(&t.elems[0])?;
                        let fact = plain(&t.elems[1])?;
                        if value == fact {
                            return Err(error(t, "distinguish the result from its proof"));
                        }
                        (Some(value), fact)
                    }
                    _ => (None, plain(&l.pat)?),
                };
                let init = l
                    .init
                    .as_ref()
                    .ok_or_else(|| error(l, "expected a value"))?;
                crate::logic::unannotated(&init.expr)?;
                if init.diverge.is_some() {
                    return Err(error(l, "let-else needs coverage"));
                }
                if let Expr::Call(c) = init.expr.as_ref()
                    && let Some(call) = self.invoke(c)?
                {
                    let hint = selected(self, &l.attrs, default)?;
                    return self.call_then(names, call, hint, loc, (tail, end, default));
                }
                if names.0.is_some() {
                    return Err(error(l, "pair binding requires a logical contract"));
                }
                let name = names.1;
                if !l.attrs.is_empty() {
                    return Err(error(l, "solver annotations require a proof step"));
                }
                let (ty, t) = self.scope.value(&init.expr, None)?;
                let mut child = self.clone();
                child.scope.push(name, ty)?;
                Ok(Code::Let(
                    loc,
                    t,
                    Box::new(child.stmts(tail, end, default)?),
                ))
            }
            Stmt::Item(Item::Fn(f)) => {
                let p = self.declaration(f, format!("{}::{}", self.current, f.sig.ident), true)?;
                let mut next = self.clone();
                next.local(&p.1);
                let rest = next.stmts(tail, end, default)?;
                Ok(Code::Local(loc, p.1, Box::new(p.2), Box::new(rest)))
            }
            Stmt::Macro(m) => self.step(&m.mac, &m.attrs, tail, end, default),
            Stmt::Expr(Expr::Macro(m), _) => self.step(&m.mac, &m.attrs, tail, end, default),
            Stmt::Expr(Expr::Call(c), _) => {
                let call = self
                    .invoke(c)?
                    .ok_or_else(|| error(c, "expected a proof call or explicit return"))?;
                self.call_then(
                    (None, String::new()),
                    call,
                    selected(self, &c.attrs, default)?,
                    loc,
                    (tail, end, default),
                )
            }
            Stmt::Expr(Expr::Return(r), _) if tail.is_empty() => {
                let v = r
                    .expr
                    .as_ref()
                    .map(|e| self.scope.value(e, self.result.as_ref()).map(|x| x.1))
                    .transpose()?;
                Ok(Code::Ret(loc, v, selected(self, &r.attrs, default)?))
            }
            Stmt::Expr(Expr::Match(m), _) if tail.is_empty() => self.by_value(m, default),
            Stmt::Expr(Expr::If(i), _) if tail.is_empty() => self.conditional(i, default),
            Stmt::Expr(e, None) if tail.is_empty() && self.result.is_some() => {
                let (_, v) = self.scope.value(e, self.result.as_ref())?;
                Ok(Code::Ret(loc, Some(v), default.clone()))
            }
            _ => Err(error(
                s,
                "unexpected instruction or code after a terminal branch",
            )),
        }
    }
}
