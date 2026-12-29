use crate::Result;
use crate::language::{Code, Hint, Site, calls::Context, logic::site, lower::message};
use syn::{Attribute, Block, Expr, Macro, Stmt, Token};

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

    pub(crate) fn assertion(
        &self,
        m: &Macro,
        attrs: &[Attribute],
        tail: &[Stmt],
        end: Site,
        default: &Hint,
    ) -> Result<Code> {
        let mut hint = selected(self, attrs, default)?;
        let (claim, proof) = m
            .parse_body_with(|input: syn::parse::ParseStream<'_>| {
                let claim = crate::math::formula::claim(input)?;
                if !input.peek(Token![,]) {
                    return Err(input.error("an assertion requires evidence or auto()"));
                }
                input.parse::<Token![,]>()?;
                let proof: Expr = input.parse()?;
                input.parse::<Option<Token![,]>>()?;
                Ok((claim, proof))
            })
            .map_err(message)?;
        let prop = self.scope.prop(&claim)?;
        crate::language::evidence::add_at(&mut hint, self, &proof, Some(&prop))?;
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
