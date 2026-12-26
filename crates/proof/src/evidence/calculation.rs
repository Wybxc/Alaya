//! An ordered calculation synthesizes an interface from its outer
//! endpoints. Only the verifier chooses a composition theorem, checks
//! every intermediate endpoint, and validates each edge.
use crate::{
    Code, Hint, Site,
    calls::Context,
    logic::{Scope, error, site},
    lower::message,
    statements::selected,
};
use alaya::{Result, Term};
use syn::{Attribute, Expr, Macro, Token, punctuated::Punctuated};

struct Row {
    at: Site,
    attrs: Vec<Attribute>,
    relation: Expr,
    proof: Expr,
}

impl syn::parse::Parse for Row {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let relation = input.parse()?;
        if !input.peek(Token![=>]) {
            return Err(input.error("each calculation edge needs => evidence or => auto()"));
        }
        input.parse::<Token![=>]>()?;
        let proof = input.parse()?;
        Ok(Self {
            at: site(&relation),
            attrs,
            relation,
            proof,
        })
    }
}

pub(super) struct Chain {
    at: Site,
    pub(super) goal: Term,
    rows: Vec<(Term, Row)>,
}

impl Chain {
    pub(super) fn read(scope: &Scope<'_>, m: &Macro) -> Result<Self> {
        let lines = m
            .parse_body_with(Punctuated::<Row, Token![;]>::parse_terminated)
            .map_err(message)?;
        let mut rows = vec![];
        // The mathematical left slot can only repeat the previous
        // infix RHS. Keep this row's source site and all its evidence.
        let mut rhs: Option<Box<Expr>> = None;
        for mut line in lines {
            if let Expr::Binary(edge) = &mut line.relation {
                if let Expr::Infer(slot) = edge.left.as_ref() {
                    if !slot.attrs.is_empty() {
                        return Err(error(slot, "invalid carried endpoint"));
                    }
                    edge.left = rhs
                        .take()
                        .ok_or_else(|| error(slot, "no preceding infix endpoint"))?;
                }
                rhs = Some(edge.right.clone());
            } else {
                rhs = None;
            }
            let p = scope.prop(&line.relation)?;
            if !matches!(&p, Term::App(f,_) if matches!(f.as_ref(), Term::App(r,_) if matches!(r.as_ref(), Term::Const(..))))
            {
                return Err(error(
                    &line.relation,
                    "a calculation needs a binary relation",
                ));
            }
            rows.push((p, line));
        }
        let (Some((Term::App(left, _), _)), Some((Term::App(_, right), _))) =
            (rows.first(), rows.last())
        else {
            return Err(error(m, "empty calculation"));
        };
        let goal = Term::App(left.clone(), right.clone());
        Ok(Self {
            at: site(m),
            goal,
            rows,
        })
    }

    pub(super) fn lower(self, ctx: &Context<'_>) -> Result<Code> {
        let mut lines = vec![];
        for (prop, row) in self.rows {
            let mut hint = selected(ctx, &row.attrs, &Hint::default())?;
            if !hint.2.is_empty() {
                return Err(error(
                    &row.relation,
                    "a calculation edge supplies its own evidence",
                ));
            }
            hint.add_at(ctx, &row.proof, Some(&prop))?;
            lines.push((row.at, prop, hint));
        }
        Ok(Code::Calc(self.at, lines).attach())
    }
}
