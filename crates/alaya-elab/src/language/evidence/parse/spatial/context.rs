//! Source names select individual occurrences. A case branch gets its own
//! scope and a copy of the incoming context, never a sibling's output.
use super::{Builder, Logic, Result, Term, Tree, error, ident};
use crate::logic::{plain, unannotated_pat};
use std::collections::BTreeSet;
use syn::{Expr, Pat, visit::Visit};

#[derive(Clone, Default)]
pub(super) struct Names(BTreeSet<String>);

/// Syntactic mentions suggest a partition for a tuple of subproofs.
/// This is a set, not a use count. Alternative branches can mention the
/// same occurrence. Each subproof still checks its exact inputs.
pub(super) fn mentioned(tree: &Tree, expression: &Expr) -> Tree {
    #[derive(Default)]
    struct Uses(BTreeSet<String>);
    impl<'ast> Visit<'ast> for Uses {
        fn visit_expr_path(&mut self, path: &'ast syn::ExprPath) {
            if let Some(name) = path.path.get_ident() {
                self.0.insert(name.to_string());
            }
        }
    }
    fn keep(tree: &Tree, uses: &Uses) -> Option<Tree> {
        match tree {
            Tree::Unit => None,
            Tree::Leaf(name, _) => uses.0.contains(name).then(|| tree.clone()),
            Tree::Pair(l, r) => match (keep(l, uses), keep(r, uses)) {
                (Some(l), Some(r)) => Some(Tree::pair(l, r)),
                (l, r) => l.or(r),
            },
        }
    }
    let mut uses = Uses::default();
    uses.visit_expr(expression);
    keep(tree, &uses).unwrap_or(Tree::Unit)
}

pub(super) fn is_selection(e: &Expr) -> bool {
    match e {
        Expr::Path(_) => true,
        Expr::Tuple(t) => t.elems.iter().all(is_selection),
        _ => false,
    }
}

impl Names {
    pub fn contains(&self, name: &str) -> bool {
        self.0.contains(name)
    }

    pub fn bind(&mut self, b: &Builder<'_, '_, '_>, pat: &Pat, p: &Term) -> Result<Tree> {
        unannotated_pat(pat)?;
        if let Pat::Tuple(t) = pat {
            if t.elems.is_empty() && *p == b.logic.emp() {
                return Ok(Tree::Unit);
            }
            if t.elems.len() < 2 {
                return Err(error(pat, "expected at least two spatial names"));
            }
            let fields: Vec<_> = t.elems.iter().collect();
            return self.parts(b, &fields, p);
        }
        let name = plain(pat)?;
        let ctx = b.parser.ctx;
        if !self.0.insert(name.clone())
            || ctx.facts.contains(&name)
            || b.frame.names.facts.contains(&name)
            || b.frame.values.has_value(&name)
            || ctx.local_function(&name)
        {
            return Err(error(pat, format!("duplicate spatial binding `{name}`")));
        }
        Ok(Tree::Leaf(name, p.clone()))
    }

    pub(super) fn parts(
        &mut self,
        b: &Builder<'_, '_, '_>,
        fields: &[&Pat],
        p: &Term,
    ) -> Result<Tree> {
        if fields.len() == 1 {
            return self.bind(b, fields[0], p);
        }
        let (l, r) = b
            .logic
            .op("BI.sep", p)
            .ok_or_else(|| error(fields[0], format!("expected sep, found {}", b.show(p))))?;
        Ok(Tree::pair(
            self.bind(b, fields[0], l)?,
            self.parts(b, &fields[1..], r)?,
        ))
    }

    pub fn select(&self, tree: &Tree, terms: &[&Expr]) -> Result<Tree> {
        self.inputs(tree, terms, &mut BTreeSet::new())
    }

    fn inputs(&self, tree: &Tree, terms: &[&Expr], used: &mut BTreeSet<String>) -> Result<Tree> {
        let (&first, rest) = terms.split_first().ok_or("missing spatial hypothesis")?;
        let selected = if let Expr::Tuple(t) = first {
            match t.elems.len() {
                0 => Tree::Unit,
                1 => return Err(error(t, "expected a pair of spatial inputs")),
                _ => self.inputs(tree, &t.elems.iter().collect::<Vec<_>>(), used)?,
            }
        } else {
            let name = ident(first)?;
            if !used.insert(name.clone()) {
                return Err(error(
                    first,
                    format!("spatial hypothesis `{name}` selected twice"),
                ));
            }
            let v = tree.find(&name).ok_or_else(|| {
                let why = if self.0.contains(&name) {
                    "already consumed"
                } else {
                    "out of scope"
                };
                error(first, format!("spatial hypothesis `{name}` is {why}"))
            })?;
            Tree::Leaf(name, v.clone())
        };
        if rest.is_empty() {
            Ok(selected)
        } else {
            Ok(Tree::pair(selected, self.inputs(tree, rest, used)?))
        }
    }
}

impl Builder<'_, '_, '_> {
    pub fn show(&self, t: &Term) -> String {
        self.show_at(t, 0)
    }

    fn show_at(&self, t: &Term, depth: usize) -> String {
        if let Some(n) = t.numeral() {
            return n.to_string();
        }
        let mut args = vec![];
        let mut f = t;
        while let Term::App(g, x) = f {
            args.push(x.as_ref());
            f = g;
        }
        if let Term::Const(id, types) = f
            && id == "List.recurse"
            && let Some((name, values)) = self
                .frame
                .values
                .profile
                .local
                .structural_call(types, &args)
        {
            let mut values = values.as_slice();
            if values.first().copied() == self.logic.model.shift(depth).ok().as_ref() {
                values = &values[1..];
            }
            let rendered = values
                .iter()
                .map(|v| self.show_at(v, depth))
                .collect::<Vec<_>>()
                .join(", ");
            return format!("{name}({rendered})");
        }
        let head = match f {
            Term::Lam(_, body) => format!("|x{depth}| {}", self.show_at(body, depth + 1)),
            Term::Var(index) if *index < depth => format!("x{}", depth - 1 - index),
            Term::Var(index) => self
                .frame
                .values
                .vars
                .iter()
                .rev()
                .nth(*index - depth)
                .map(|x| x.0.clone())
                .unwrap_or_else(|| format!("#{index}")),
            Term::Const(id, _)
                if id.starts_with("BI.")
                    && !args.is_empty()
                    && args.last().copied() == self.logic.model.shift(depth).ok().as_ref() =>
            {
                args.pop();
                if id == "BI.emp" {
                    "emp()".to_owned()
                } else {
                    id[3..].to_owned()
                }
            }
            Term::Const(id, _)
                if args.last().copied() == self.logic.model.shift(depth).ok().as_ref()
                    && self.frame.values.profile.definitions.iter().any(|d| d.id == *id &&
                        matches!(d.args.first(), Some(crate::Ty::Con(model, _)) if model == "BI")) =>
            {
                args.pop();
                let name = id.rsplit('.').next().unwrap_or(id);
                if self.frame.values.profile.abbreviation(name) {
                    name.to_owned()
                } else {
                    id.replace('.', "::")
                }
            }
            Term::Const(id, _) => id.clone(),
            Term::App(..) => unreachable!("application head was already separated"),
        };
        if args.is_empty() {
            return head;
        }
        let params = args
            .iter()
            .rev()
            .map(|a| self.show_at(a, depth))
            .collect::<Vec<_>>()
            .join(", ");
        format!("{head}({params})")
    }

    pub fn display(&self, tree: &Tree, target: &Term) -> String {
        let mut inputs = vec![];
        tree.leaves(&mut inputs);
        let rest = inputs
            .iter()
            .map(|(n, t)| format!("{n}: {}", self.show(t)))
            .collect::<Vec<_>>()
            .join(", ");
        let depth = self.frame.values.vars.len();
        let facts = &self.parser.ctx.facts;
        let mut reusable: Vec<_> = facts
            .names()
            .filter_map(|n| {
                let p = facts.get(n, depth).ok()??;
                Some(format!("{n}: {}", self.show(&p)))
            })
            .collect();
        for name in &self.frame.names.facts {
            if let Ok(Some((_, p))) = self.frame.premise(name) {
                reusable.push(format!("{name}: {}", self.show(&p)));
            }
        }
        let context = if reusable.is_empty() {
            String::new()
        } else {
            format!("facts [{}], ", reusable.join(", "))
        };
        format!("{context}spatial [{rest}] ⊢ {}", self.show(target))
    }
}

/// Match whole hypotheses first, then descend through separating goals.
/// Only explicit decomposition can expose the children of a hypothesis.
pub(super) fn matching(
    logic: &Logic,
    target: &Term,
    pool: &mut Vec<(&str, &Term)>,
) -> Option<Tree> {
    if let Some(i) = pool.iter().position(|(_, p)| *p == target) {
        let (name, p) = pool.remove(i);
        return Some(Tree::Leaf(name.to_owned(), p.clone()));
    }
    if *target == logic.emp() {
        return Some(Tree::Unit);
    }
    let (p, q) = logic.op("BI.sep", target)?;
    Some(Tree::pair(
        matching(logic, p, pool)?,
        matching(logic, q, pool)?,
    ))
}
