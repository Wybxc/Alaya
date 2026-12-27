use crate::Result;
use crate::language::{
    Code, Hint, Site,
    calls::Context,
    logic::{error, site},
    lower::message,
};
use syn::{Attribute, Block, Expr, Macro, Stmt, Token, punctuated::Punctuated};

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

    pub(crate) fn step(
        &self,
        m: &Macro,
        attrs: &[Attribute],
        tail: &[Stmt],
        end: Site,
        default: &Hint,
    ) -> Result<Code> {
        let mut hint = selected(self, attrs, default)?;
        if m.path.is_ident("by_contract") {
            if !tail.is_empty() {
                return Err(error(m, "a quoted derivation must finish the function"));
            }
            let e = m.parse_body::<Expr>().map_err(message)?;
            let mut root = self.clone();
            root.quoted = true;
            root.scope.vars.clear();
            root.facts = Default::default();
            hint.add_at(&root, &e, None)?;
            return Ok(Code::Contract(site(m), hint));
        }
        let args = m
            .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
            .map_err(message)?
            .into_iter()
            .collect::<Vec<_>>();
        let [claim, proof] = args.as_slice() else {
            return Err(error(m, "an assertion requires evidence or auto()"));
        };
        let prop = self.scope.prop(claim)?;
        hint.add_at(self, proof, Some(&prop))?;
        let next = self.stmts(tail, end, default)?;
        Ok(Code::Establish(
            site(m),
            String::new(),
            prop,
            hint,
            Box::new(next),
        ))
    }

    pub fn stmts(&self, ss: &[Stmt], end: Site, default: &Hint) -> Result<Code> {
        self.function_body(ss, end, default).map(Code::attach)
    }
}
