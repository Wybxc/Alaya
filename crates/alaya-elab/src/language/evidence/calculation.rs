//! An ordered calculation synthesizes an interface from its outer
//! endpoints. Only the verifier chooses a composition theorem, checks
//! every intermediate endpoint, and validates each edge.
use crate::language::{
    Code, Hint, Site,
    calls::Context,
    logic::{Scope, error, site},
    lower::message,
    statements::selected,
};
use crate::{Result, Term, Ty};
use syn::{Attribute, Expr, Macro, Token, punctuated::Punctuated};

mod kw {
    syn::custom_keyword!(by);
}

enum Justification {
    Exact(Box<Expr>),
    By(super::parse::Reasons),
}

struct Row {
    at: Site,
    attrs: Vec<Attribute>,
    relation: Expr,
    proof: Justification,
}

impl syn::parse::Parse for Row {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let relation = input.parse()?;
        let proof = if input.peek(kw::by) {
            input.parse::<kw::by>()?;
            let mut reasons = Punctuated::new();
            reasons.push_value(input.parse()?);
            while input.peek(Token![,]) {
                reasons.push_punct(input.parse()?);
                reasons.push_value(input.parse()?);
            }
            Justification::By(reasons)
        } else if input.peek(Token![=>]) {
            input.parse::<Token![=>]>()?;
            Justification::Exact(input.parse()?)
        } else {
            return Err(input.error("each calculation edge needs by evidence or => evidence"));
        };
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

pub(super) fn relation(p: &Term) -> Option<(&str, &[Ty], &Term, &Term)> {
    if let Term::App(f, y) = p
        && let Term::App(op, x) = f.as_ref()
        && let Term::Const(id, types) = op.as_ref()
    {
        Some((id, types, x, y))
    } else {
        None
    }
}

/// This determines the proposition of an unannotated binding. It does
/// not provide evidence, choose a lemma or extend the verifier's table.
fn conclusion(scope: &Scope<'_>, m: &Macro, rows: &[(Term, Row)]) -> Result<Term> {
    let Some(((first, row), rest)) = rows.split_first() else {
        return Err(error(m, "empty calculation"));
    };
    let read = |line: &Row| error(&line.relation, "a calculation needs a binary relation");
    let (mut op, mut types, start, mut end) = relation(first).ok_or_else(|| read(row))?;
    for (p, row) in rest {
        let (next, actual, _, y) = relation(p).ok_or_else(|| read(row))?;
        let mut matches = scope
            .profile
            .composition
            .iter()
            .filter(|j| j.left == op && j.right == next);
        // Equality on exactly one side changes the corresponding
        // endpoint. Keep the other relation's entire instantiated head.
        if (op == "Eq") != (next == "Eq") {
            if matches.next().is_some() {
                return Err(error(
                    &row.relation,
                    "ambiguous composition with equality transport",
                ));
            }
            let eq_types = if op == "Eq" { types } else { actual };
            if eq_types.len() != 1 {
                return Err(error(&row.relation, "expected one equality type argument"));
            }
            if op == "Eq" {
                op = next;
                types = actual;
            }
            end = y;
            continue;
        }
        if actual != types {
            return Err(error(&row.relation, "different relation type arguments"));
        }
        op = match (matches.next(), matches.next()) {
            (Some(j), None) => &j.result,
            // A homogeneous chain has a syntactic expected type even
            // when the checker removed its transitivity rule as an alias.
            (None, _) if op == next => op,
            (None, _) => {
                return Err(error(
                    &row.relation,
                    format!("no registered composition for {op} then {next}"),
                ));
            }
            _ => {
                return Err(error(
                    &row.relation,
                    format!("ambiguous composition for {op} then {next}"),
                ));
            }
        };
        end = y;
    }
    Ok(Term::Const(op.to_owned(), types.to_vec())
        .app(start.clone())
        .app(end.clone()))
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
            rows.push((p, line));
        }
        let goal = conclusion(scope, m, &rows)?;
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
            let evidence = match &row.proof {
                Justification::Exact(e) => super::parse::Evidence::Expression(e),
                Justification::By(reasons) => super::parse::Evidence::By(reasons),
            };
            super::add_evidence(&mut hint, ctx, evidence, Some(&prop))?;
            lines.push((row.at, prop, hint));
        }
        Ok(Code::Calc(self.at, lines).attach())
    }
}
