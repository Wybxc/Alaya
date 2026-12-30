//! Computation is checked equality. Definitions lower to library recursors,
//! whose constructor equations have ordinary proof constants. Neither the
//! body of an abbreviation nor a reduction proposed here is trusted.
use super::{Context, Frame, Head, Parser};
use crate::{BETA_FUEL, Definition, Result, Term, Transparency, Ty};

fn application(value: &Term) -> (&Term, Vec<&Term>) {
    let mut head = value;
    let mut args = vec![];
    while let Term::App(g, x) = head {
        args.push(x.as_ref());
        head = g;
    }
    args.reverse();
    (head, args)
}

/// The recursor moves its structural parameter before all other parameters.
/// Abstract over the remaining arguments in the order emitted by `structural`,
/// so recursive calls under quantifiers still refer to the public definition.
fn recursive_call(d: &Definition, types: &[Ty], tail: &Term) -> Result<Term> {
    let (_, args) = application(&d.body);
    let [_, _, Term::Var(index), rest @ ..] = args.as_slice() else {
        return Err("expected a structural parameter".into());
    };
    let n = d.args.len();
    if *index >= n || rest.len() + 1 != n {
        return Err("invalid structural parameter".into());
    }
    let mut values = Vec::with_capacity(n);
    let mut parameters = vec![];
    for (i, ty) in d.args.iter().enumerate() {
        if n - 1 - i == *index {
            values.push(tail.shift(rest.len())?);
        } else {
            if *rest[parameters.len()] != Term::Var(n - 1 - i) {
                return Err("invalid order of generalized parameters".into());
            }
            parameters.push(ty.instantiate(types)?);
            values.push(Term::Var(rest.len() - parameters.len()));
        }
    }
    let body = d.call(types, values);
    Ok(parameters
        .into_iter()
        .rev()
        .fold(body, |b, a| Term::lam(a, b)))
}

/// A type probe computes the same constructor equation as elaboration
/// without emitting evidence or looking for a proof of the result.
struct Reduction {
    result: Term,
    equation: Option<(String, Term)>,
    recursor: Option<Recursor>,
}

struct Recursor {
    rule: &'static str,
    types: Vec<Ty>,
    parameters: Vec<Term>,
    arguments: Vec<Term>,
}

impl Context<'_> {
    pub(super) fn expanded(&self, f: &Frame<'_>, source: &Term) -> Result<Term> {
        Ok(self.reduction(f, source)?.result)
    }

    fn reduction(&self, f: &Frame<'_>, source: &Term) -> Result<Reduction> {
        let value = source.normal()?;
        let (Term::Const(id, types), _) = application(&value) else {
            return Err("expected a structural definition".into());
        };
        let Some(d) = f
            .values
            .profile
            .definitions
            .iter()
            .find(|d| &d.id == id && d.transparency == Transparency::Transparent)
        else {
            return self.recursor(f, &value, None);
        };
        let expanded = d.unfold(&value)?.normal()?;
        let mut reduction = if matches!(application(&d.body).0, Term::Const(name, _) if name == "List.recurse")
        {
            self.recursor(f, &expanded, Some((d, types)))?
        } else {
            Reduction {
                result: expanded,
                equation: None,
                recursor: None,
            }
        };
        let goal = Term::eq(
            d.result.instantiate(types)?,
            value,
            reduction.result.clone(),
        );
        reduction.equation = Some((d.id.clone(), goal));
        Ok(reduction)
    }

    fn recursor(
        &self,
        f: &Frame<'_>,
        value: &Term,
        named: Option<(&Definition, &[Ty])>,
    ) -> Result<Reduction> {
        let (head, args) = application(value);
        let Term::Const(id, types) = head else {
            return Err("expected a structural definition".into());
        };
        let ([a, _], [base, step, xs, rest @ ..]) = (types.as_slice(), args.as_slice()) else {
            return Err("expected a fully applied structural definition".into());
        };
        if id != "List.recurse" {
            return Err("expected a structural definition".into());
        }
        let subject = self.facts.head(f.values.vars.len(), xs)?;
        let mut parameters = vec![(*base).clone(), (*step).clone()];
        let (rule, mut result) = if *subject == Term::nil(a.clone()) {
            ("List.recurse_nil", (*base).clone())
        } else if let Ok(([element], item, tail)) = subject.binary_args("List.cons")
            && element == a
        {
            let rec = match named {
                Some((d, types)) => recursive_call(d, types, tail)?,
                None => head.clone().apps(parameters.clone()).app(tail.clone()),
            };
            parameters.extend([item.clone(), tail.clone()]);
            (
                "List.recurse_cons",
                (*step).clone().apps([item.clone(), tail.clone(), rec]),
            )
        } else {
            return Err("match the argument of the definition before unfolding it".into());
        };
        let arguments = rest.iter().copied().cloned().collect::<Vec<_>>();
        result = result.apps(arguments.clone());
        Ok(Reduction {
            result: result.normal()?,
            equation: None,
            recursor: Some(Recursor {
                rule,
                types: types.clone(),
                parameters,
                arguments,
            }),
        })
    }
}

impl<'a> Parser<'_, 'a> {
    /// A checked conversion accounts for beta redexes introduced when the
    /// planner substitutes a local function for its slot in a proposition.
    pub(super) fn convert(&mut self, f: &Frame<'a>, claim: Term, proof: String) -> String {
        self.emit(f, None, Head::Change(claim, BETA_FUEL), vec![proof])
    }

    pub(super) fn compute(&mut self, f: &Frame<'a>, source: &Term) -> Result<(Term, String)> {
        let Reduction {
            result,
            equation,
            recursor,
        } = self.ctx.reduction(f, source)?;
        let mut proof = if let Some(rec) = recursor {
            let theorem = self.emit(f, None, Head::Rule(rec.rule.to_owned(), rec.types), vec![]);
            let mut node = self.emit(f, None, Head::Specialize(rec.parameters), vec![theorem]);
            for x in rec.arguments {
                let arg = self.emit(f, None, Head::Refl(x), vec![]);
                node = self.emit(f, None, Head::Congr, vec![node, arg]);
            }
            self.emit(f, None, Head::Normalize(BETA_FUEL), vec![node])
        } else {
            self.emit(f, None, Head::Refl(result.clone()), vec![])
        };
        if let Some((id, goal)) = equation {
            proof = self.emit(f, None, Head::Unfold(id, goal), vec![proof]);
        }
        Ok((result, proof))
    }

    /// Lift an explicit equality over applications. Under a binder a
    /// separate extensionality proof would be needed. Never capture a name.
    pub(super) fn substitute(
        &mut self,
        f: &Frame<'a>,
        t: &Term,
        x: &Term,
        y: &Term,
        reason: &str,
    ) -> Result<Option<(Term, String)>> {
        if self.ctx.facts.agrees(f.values.vars.len(), 0, t, x)? {
            return Ok(Some((y.clone(), reason.into())));
        }
        let Term::App(g, u) = t else { return Ok(None) };
        let left = self.substitute(f, g, x, y, reason)?;
        let right = self.substitute(f, u, x, y, reason)?;
        if left.is_none() && right.is_none() {
            return Ok(None);
        }
        let mut refl = |v: &Term| (v.clone(), self.emit(f, None, Head::Refl(v.clone()), vec![]));
        let (h, func) = left.unwrap_or_else(|| refl(g));
        let (v, arg) = right.unwrap_or_else(|| refl(u));
        let target = h.app(v);
        let proof = self.emit(f, None, Head::Congr, vec![func, arg]);
        Ok(Some((target, proof)))
    }
}
