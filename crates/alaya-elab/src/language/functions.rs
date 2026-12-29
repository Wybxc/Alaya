//! Ordinary expressions for staged proof functions. Every branch must return evidence.
mod binding;
mod pattern;
use crate::Result;
use crate::language::{
    Code, Hint, Site,
    calls::Context,
    logic::{error, site},
    statements::selected,
};
pub(crate) use binding::Abbreviation;
pub(crate) use pattern::Pattern;
use syn::{Expr, Item, Stmt};

impl Context<'_> {
    pub fn function_body(&self, statements: &[Stmt], end: Site, default: &Hint) -> Result<Code> {
        let Some((s, tail)) = statements.split_first() else {
            return Err(format!(
                "{}:{}: missing proof result, write auto() for a hole",
                end.0, end.1
            ));
        };
        if let Some(code) = super::evidence::proof_mode(self, statements, default)? {
            return Ok(code);
        }
        let loc = site(s);
        match s {
            Stmt::Local(_) if self.facts.starting_induction() => {
                self.before_induction(statements, default)
            }
            Stmt::Local(l) => self.binding(l, tail, end, default),
            Stmt::Item(Item::Fn(f)) if super::lower::abbreviation(f) => {
                let name = f.sig.ident.to_string();
                if self.facts.contains(&name)
                    || self.scope.vars.iter().any(|(n, _)| *n == name)
                    || self.local_function(&name)
                {
                    return Err(error(&f.sig.ident, format!("duplicate local name {name}")));
                }
                let mut profile = self.scope.profile.clone();
                profile.declare_local(f)?;
                let mut next = self.clone();
                next.scope.profile = &profile;
                next.stmts(tail, end, default)
            }
            Stmt::Item(Item::Fn(f)) => {
                let p = self.declaration(f, format!("{}::{}", self.current, f.sig.ident), true)?;
                let mut next = self.clone();
                next.local(&p.1);
                let rest = next.stmts(tail, end, default)?;
                Ok(Code::Local(loc, p.1, Box::new(p.2), Box::new(rest)))
            }
            Stmt::Macro(m)
                if m.mac.path.is_ident("calc") && m.semi_token.is_none() && tail.is_empty() =>
            {
                let expr = Expr::Macro(syn::ExprMacro {
                    attrs: vec![],
                    mac: m.mac.clone(),
                });
                self.result_expr(&expr, &selected(self, &m.attrs, default)?)
            }
            Stmt::Macro(m) if m.mac.path.is_ident("assert") => {
                self.assertion(&m.mac, &m.attrs, tail, end, default)
            }
            Stmt::Macro(m) if m.mac.path.is_ident("by_contract") => {
                Err(error(m, "by_contract! must be the entire declaration body"))
            }
            Stmt::Expr(Expr::Return(r), _) if tail.is_empty() => {
                let e = r
                    .expr
                    .as_deref()
                    .ok_or_else(|| error(r, "missing proof result"))?;
                self.result_expr(e, &selected(self, &r.attrs, default)?)
            }
            Stmt::Expr(e, None) if tail.is_empty() => self.result_expr(e, default),
            _ => Err(error(s, "expected a binding or a final proof expression")),
        }
    }

    pub(crate) fn result_expr(&self, e: &Expr, default: &Hint) -> Result<Code> {
        let mut hint = default.clone();
        if !hint.2.is_empty() {
            return Err(error(e, "the result expression supplies its own evidence"));
        }
        if matches!(e, Expr::Block(_) | Expr::Match(_) | Expr::If(_))
            && let Some(crate::language::Access::Only(ids)) = &default.1
        {
            hint.1 = None;
            return Ok(self.result_expr(e, &hint)?.attach().restrict(
                site(e),
                ids.clone(),
                self.facts.starting_induction(),
            ));
        }
        match e {
            Expr::Block(b) if b.label.is_none() && b.attrs.is_empty() => {
                self.block(&b.block, default)
            }
            Expr::Block(_) => Err(error(e, "unexpected block modifiers")),
            Expr::Match(m) => self.by_value(m, default),
            Expr::If(i) => self.conditional(i, default),
            Expr::Tuple(pair)
                if self.result.is_some() && pair.elems.len() == 2 && pair.attrs.is_empty() =>
            {
                let (_, witness) = self.scope.value(&pair.elems[0], self.result.as_ref())?;
                let expected = self.goal()?.bind("Exists")?.1.open(&witness)?;
                crate::language::evidence::add_at(
                    &mut hint,
                    self,
                    &pair.elems[1],
                    Some(&expected),
                )?;
                Ok(Code::Ret(site(e), Some(witness), hint))
            }
            _ => {
                crate::language::evidence::add_at(&mut hint, self, e, Some(&self.goal()?))?;
                Ok(if self.result.is_some() {
                    Code::Conclude(site(e), hint)
                } else {
                    Code::Ret(site(e), None, hint)
                })
            }
        }
    }
}
