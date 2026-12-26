use crate::{
    Code, Hint, Invocation, Site,
    calls::Context,
    logic::{error, plain, site},
    lower::message,
};
use alaya::{Result, Ty};
use syn::{Attribute, Block, Expr, Item, Macro, Pat, Stmt, Token, punctuated::Punctuated};

fn selected(ctx: &Context<'_>, attrs: &[Attribute], default: &Hint) -> Result<Hint> {
    if attrs.is_empty() {
        Ok(default.clone())
    } else {
        ctx.hint(attrs)
    }
}

impl Context<'_> {
    pub fn block(&self, b: &Block, default: &Hint) -> Result<Code> {
        let end = b.brace_token.span.close().start();
        self.stmts(&b.stmts, (end.line, end.column + 1), default)
    }

    fn call_then(
        &self,
        name: String,
        inv: Invocation,
        ty: Option<Ty>,
        hint: Hint,
        site: Site,
        continuation: (&[Stmt], Site, &Hint),
    ) -> Result<Code> {
        let mut child = self.clone();
        if let Some(t) = ty {
            child.scope.push(name.clone(), t)?
        }
        if !name.is_empty() {
            child.facts.push(name.clone())
        }
        let (tail, end, default) = continuation;
        let next = child.stmts(tail, end, default)?;
        Ok(Code::Invoke(site, name, inv, hint, Box::new(next)))
    }

    fn step(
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
            let lines = m.parse_body_with(Block::parse_within).map_err(message)?;
            let mut result = vec![];
            for s in &lines {
                let Stmt::Expr(e, None | Some(_)) = s else {
                    return Err(error(s, "expected a relation"));
                };
                let Expr::Binary(b) = e else {
                    return Err(error(e, "expected a binary relation"));
                };
                let h = selected(self, &b.attrs, default)?;
                result.push((site(e), self.scope.prop(e)?, h));
            }
            return Ok(Code::Calc(site(m), result));
        }
        let xs = m
            .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
            .map_err(message)?
            .into_iter()
            .collect::<Vec<_>>();
        let hint = selected(self, attrs, default)?;
        let s = site(m);
        if m.path.is_ident("show") {
            let [p] = xs.as_slice() else {
                return Err(error(m, "show!(proposition)"));
            };
            if !tail.is_empty() || self.result.is_some() {
                return Err(error(m, "show must finish a Unit proof"));
            }
            let name = "$shown".to_owned();
            let ret = Code::Ret(s, None, Hint("auto".into(), Some(vec![name.clone()])));
            return Ok(Code::Establish(
                s,
                name,
                self.scope.prop(p)?,
                hint,
                Box::new(ret),
            ));
        }
        let (name, p) = match xs.as_slice() {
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
        if !name.is_empty() {
            child.facts.push(name.clone())
        }
        let next = child.stmts(tail, end, default)?;
        Ok(Code::Establish(
            s,
            name,
            self.scope.prop(p)?,
            hint,
            Box::new(next),
        ))
    }

    pub fn stmts(&self, ss: &[Stmt], end: Site, default: &Hint) -> Result<Code> {
        let Some((s, tail)) = ss.split_first() else {
            return Ok(Code::Ret(end, None, default.clone()));
        };
        let loc = site(s);
        match s {
            Stmt::Local(l) => {
                let name = if matches!(l.pat, Pat::Wild(_)) {
                    String::new()
                } else {
                    plain(&l.pat)?
                };
                let init = l
                    .init
                    .as_ref()
                    .ok_or_else(|| error(l, "expected a value"))?;
                if init.diverge.is_some() {
                    return Err(error(l, "let-else needs coverage"));
                }
                if let Expr::Call(c) = init.expr.as_ref()
                    && let Some((inv, ty)) = self.invoke(c)?
                {
                    let hint = selected(self, &l.attrs, default)?;
                    return self.call_then(name, inv, ty, hint, loc, (tail, end, default));
                }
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
                next.laws.push(p.1.clone());
                let rest = next.stmts(tail, end, default)?;
                Ok(Code::Local(loc, p.1, Box::new(p.2), Box::new(rest)))
            }
            Stmt::Macro(m) => self.step(&m.mac, &m.attrs, tail, end, default),
            Stmt::Expr(Expr::Macro(m), _) => self.step(&m.mac, &m.attrs, tail, end, default),
            Stmt::Expr(Expr::Call(c), _) => {
                let (inv, ty) = self
                    .invoke(c)?
                    .ok_or_else(|| error(c, "expected a proof call or explicit return"))?;
                self.call_then(
                    String::new(),
                    inv,
                    ty,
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
