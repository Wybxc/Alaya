use super::{Binder, Binding, Head, Names, Obligation, Parameter, ProofExpr};
use crate::{Direction, Edge, Result, Term, Ty};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

// These fields are names in the emitted Rust, not escaped literals.
// Require one complete identifier, without hidden tokens or comments.
fn local(name: &str) -> Result<()> {
    let ok = syn::parse_str::<syn::Ident>(name).is_ok_and(|id| id == name);
    if !ok {
        return Err(format!("invalid Rust evidence name {name:?}"));
    }
    Ok(())
}

fn path(id: &str) -> Option<String> {
    let path = id.replace('.', "::");
    let parsed = syn::parse_str::<syn::Path>(&path).ok()?;
    (parsed.segments.iter().all(|s| s.arguments.is_empty())
        && crate::language::logic::path(&parsed).ok()?.as_str() == id)
        .then_some(path)
}

fn generic(ts: &[Ty], value: bool) -> String {
    if ts.is_empty() {
        return String::new();
    }
    let args = ts.iter().map(ty).collect::<Vec<_>>().join(", ");
    format!("{}<{args}>", if value { "::" } else { "" })
}

// Escape a single symbol in an open signature, never a syntax tree.
fn symbol(kind: &str, id: &str, ts: &[Ty]) -> String {
    let mut args = vec![format!("{id:?}")];
    args.extend(ts.iter().map(ty));
    format!("{kind}!({})", args.join(", "))
}

fn ty(t: &Ty) -> String {
    match t {
        Ty::Prop => "Prop".into(),
        Ty::Param(i) => format!("T{i}"),
        Ty::Con(id, ts) => {
            if let Some(name) = path(id)
                && id != "Prop"
                && id
                    .strip_prefix('T')
                    .is_none_or(|s| s.parse::<usize>().is_err())
            {
                format!("{name}{}", generic(ts, false))
            } else {
                symbol("type_symbol", id, ts)
            }
        }
        Ty::Arrow(a, b) => format!("fn({}) -> {}", ty(a), ty(b)),
    }
}

impl Names {
    fn term(&self, t: &Term) -> Result<String> {
        match t {
            Term::Var(i) => self
                .vars
                .get(*i)
                .cloned()
                .ok_or_else(|| format!("unknown value {i}")),
            Term::Const(id, ts) => Ok(
                if let Some(name) = path(id)
                    && !self.vars.contains(id)
                {
                    format!("{name}{}", generic(ts, true))
                } else {
                    symbol("symbol", id, ts)
                },
            ),
            Term::Lam(a, b) => {
                let x = format!("v{}", self.vars.len());
                let mut env = self.clone();
                env.vars.insert(0, x.clone());
                Ok(format!("|{x}: {}| {}", ty(a), env.term(b)?))
            }
            Term::App(..) => {
                if let Ok((_, lhs, rhs)) = t.equation() {
                    let side = |x: &Term| -> Result<String> {
                        let text = self.term(x)?;
                        Ok(if matches!(x, Term::Lam(..)) || x.equation().is_ok() {
                            format!("({text})")
                        } else {
                            text
                        })
                    };
                    return Ok(format!("{} == {}", side(lhs)?, side(rhs)?));
                }
                let mut args = vec![];
                let mut f = t;
                while let Term::App(g, x) = f {
                    args.push(self.term(x)?);
                    f = g;
                }
                args.reverse();
                let head = self.term(f)?;
                let callee = if matches!(f, Term::Lam(..)) {
                    format!("({head})")
                } else {
                    head
                };
                Ok(format!("{callee}({})", args.join(", ")))
            }
        }
    }

    fn render(&self, op: &Head, children: &[String]) -> Result<String> {
        let t = |x: &Term| self.term(x);
        let ts = |xs: &[Term]| xs.iter().map(t).collect::<Result<Vec<_>>>();
        Ok(match (op, children) {
            (Head::Premise(i), []) => self.facts.get(*i).cloned().ok_or("missing assumption")?,
            (Head::LocalFact(_), []) => {
                return Err("resolve named assumptions before quotation".into());
            }
            (Head::Rule(id, types), []) => format!(
                "rule{}({})",
                generic(types, true),
                path(id).unwrap_or_else(|| format!("{id:?}"))
            ),
            (Head::Lift, [a]) => format!("weaken({a})"),
            (Head::Introduce, [a]) => format!("intro({a})"),
            (Head::Specialize(args), [a]) => {
                let mut parts = vec![a.clone()];
                parts.extend(ts(args)?);
                format!("specialize({})", parts.join(", "))
            }
            (Head::ModusPonens, [a, b]) => format!("modus_ponens({a}, {b})"),
            (Head::Both, [a, b]) => format!("And::intro({a}, {b})"),
            (Head::Left, [a]) => format!("And::left({a})"),
            (Head::Right, [a]) => format!("And::right({a})"),
            (Head::Witness(goal, x), [a]) => format!("Exists::intro({}, {}, {a})", t(goal)?, t(x)?),
            (Head::Eliminate(result), [a, b]) => format!("Exists::elim({a}, {b}, {})", t(result)?),
            (Head::Refl(x), []) => format!("Eq::refl({})", t(x)?),
            (Head::Symm, [a]) => format!("Eq::symm({a})"),
            (Head::Trans, [a, b]) => format!("Eq::trans({a}, {b})"),
            (Head::Congr, [a, b]) => format!("Eq::congr({a}, {b})"),
            (Head::Funext, [a]) => format!("funext({a})"),
            (Head::Rewrite(dir, path, x, y), [a]) => {
                let dir = match dir {
                    Direction::Forward => "forward",
                    Direction::Backward => "backward",
                };
                let loc = path
                    .iter()
                    .map(|e| match e {
                        Edge::Fn => "function",
                        Edge::Arg => "argument",
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "rewrite(\n        {a}, {dir}, [{loc}],\n        {},\n        {},\n    )",
                    t(x)?,
                    t(y)?
                )
            }
            (Head::Transport, [a, b]) => format!("transport({a}, {b})"),
            (Head::Change(goal, n), [a]) => format!("change({}, {a}, {n})", t(goal)?),
            (Head::Normalize(n), [a]) => format!("normalize({a}, {n})"),
            (Head::Unfold(id, goal), [a]) => format!("unfold({id:?}, {}, {a})", t(goal)?),
            (Head::Hole(None), []) => "_".into(),
            (Head::Hole(Some(p)), []) => format!("hole({})", t(p)?),
            _ => return Err("wrong proof arity".into()),
        })
    }
}

fn context<'a>(all: &'a BTreeMap<Option<String>, Names>, id: &Option<String>) -> Result<&'a Names> {
    all.get(id).ok_or_else(|| format!("missing scope {id:?}"))
}

fn within(frame: &Option<String>, body: String) -> String {
    match frame {
        Some(name) => format!("within({name}, {body})"),
        None => body,
    }
}

pub(super) fn proof(job: &Obligation, e: &ProofExpr) -> Result<String> {
    let root = Names::root(job);
    let mut text = String::new();
    writeln!(text, "proof!({:?}, {{", job.claim.name).unwrap();
    for (name, t) in root.vars.iter().zip(&job.claim.vars).rev() {
        writeln!(text, "    // {name}: {}", ty(t)).unwrap();
    }
    for (name, p) in root.facts.iter().zip(&job.claim.hypotheses).rev() {
        writeln!(text, "    // {name}: {}", root.term(p)?).unwrap();
    }
    writeln!(text, "    // Goal: {}", root.term(&job.claim.target)?).unwrap();
    let mut scopes = BTreeMap::from([(None, root)]);
    let mut proofs = BTreeSet::new();
    for Binder(name, parent, b) in &e.binders {
        local(name)?;
        if scopes.contains_key(&Some(name.clone())) {
            return Err(format!("duplicate context {name}"));
        }
        let env = context(&scopes, parent)?;
        let rhs = match b {
            Parameter::Arbitrary(a) => format!("arbitrary::<{}>()", ty(a)),
            Parameter::Assume(p) => format!("assume({})", env.term(p)?),
        };
        writeln!(text, "    let {name} = {};", within(parent, rhs)).unwrap();
        scopes.insert(Some(name.clone()), env.extend(name.clone(), b));
    }
    for Binding(name, frame, op, args) in &e.lets {
        local(name)?;
        for child in args {
            if !proofs.contains(child) {
                return Err(format!("missing earlier evidence {child:?}"));
            }
        }
        if !proofs.insert(name.clone()) {
            return Err(format!("duplicate proof {name}"));
        }
        let rhs = context(&scopes, frame)?.render(op, args)?;
        writeln!(text, "    let {name} = {};", within(frame, rhs)).unwrap();
    }
    if !proofs.contains(&e.result) {
        return Err(format!("missing result {:?}", e.result));
    }
    writeln!(text, "    {}\n}});\n", e.result).unwrap();
    Ok(text)
}
