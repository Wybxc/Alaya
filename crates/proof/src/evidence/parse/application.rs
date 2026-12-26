//! One telescope for registered rules, local functions and quantified
//! evidence parameters. Synthesis and checking use the same elimination
//! sequence. The checker independently validates all applications.
use super::{Context, Frame, Head, Parameter, Parser, call_path, error, path};
use crate::{Invocation, logic::Scope};
use alaya::{Result, Term};
use syn::{Expr, ExprCall};

impl Frame<'_> {
    fn premise(&self, name: &str) -> Result<Option<(Head, Term)>> {
        let (mut index, mut depth) = (0, 0);
        for (n, param) in self.path.iter().rev() {
            match param {
                Parameter::Arbitrary(_) => depth += 1,
                Parameter::Assume(p) if n == name => {
                    return Ok(Some((Head::Premise(index), p.shift(depth)?)));
                }
                Parameter::Assume(_) => index += 1,
            }
        }
        Ok(None)
    }
}

enum Argument<'a> {
    Values(Vec<Term>),
    Evidence(&'a Expr, Term),
}

struct Application<'a> {
    head: Head,
    steps: Vec<Argument<'a>>,
    result: Term,
}

impl Context<'_> {
    fn application<'e>(
        &self,
        scope: &Scope<'_>,
        c: &'e ExprCall,
        local: Option<(Head, Term)>,
    ) -> Result<Option<Application<'e>>> {
        let symbol = call_path(c)?;
        let name = path(symbol)?;
        let depth = scope.vars.len();
        let args = c.args.iter().collect::<Vec<_>>();
        let assumption = match local {
            Some(p) => Some(p),
            None => self
                .facts
                .get(&name, depth)?
                .map(|p| (Head::LocalFact(name.clone()), p)),
        };
        let (head, values, mut p) = if let Some((op, p)) = assumption {
            if !scope.type_args(symbol)?.is_empty() {
                return Err(error(symbol, "a hypothesis is monomorphic"));
            }
            (op, vec![], p)
        } else {
            let Some(schema) = self.schema(symbol, depth)? else {
                return Ok(None);
            };
            let instance = schema.apply(scope, symbol, &args)?;
            let Invocation(id, types, values) = instance.invocation;
            let op = if schema.local {
                Head::LocalFact(id)
            } else {
                Head::Rule(id, types)
            };
            (op, values, instance.formula)
        };
        let mut steps = vec![];
        let n = values.len();
        if n > 0 {
            steps.push(Argument::Values(values));
        }
        for arg in args.into_iter().skip(n) {
            if let Ok((a, body)) = p.bind("Forall") {
                let (_, value) = scope.value(arg, Some(a))?;
                p = body.open(&value)?;
                steps.push(Argument::Values(vec![value]));
            } else if let Ok((_, required, rest)) = p.binary_args("Imp") {
                steps.push(Argument::Evidence(arg, required.clone()));
                p = rest.clone();
            } else {
                return Err(error(arg, format!("{name} takes no further arguments")));
            }
        }
        Ok(Some(Application {
            head,
            steps,
            result: p,
        }))
    }

    pub(crate) fn application_result(&self, c: &ExprCall) -> Result<Option<Term>> {
        Ok(self.application(&self.scope, c, None)?.map(|a| a.result))
    }
}

impl<'a> Parser<'_, 'a> {
    pub(super) fn application(
        &mut self,
        f: &Frame<'a>,
        c: &ExprCall,
        preferred: Option<String>,
    ) -> Result<String> {
        let symbol = call_path(c)?;
        let name = path(symbol)?;
        let local = f.premise(&name)?;
        let app = self.ctx.application(&f.values, c, local)?.ok_or_else(|| {
            error(
                c,
                format!("unknown evidence operation or wrong arity {name}"),
            )
        })?;
        let count = app.steps.len();
        let mut h = self.emit(
            f,
            if count == 0 { preferred.clone() } else { None },
            app.head,
            vec![],
        );
        for (i, arg) in app.steps.into_iter().enumerate() {
            let label = if i + 1 == count {
                preferred.clone()
            } else {
                None
            };
            h = match arg {
                Argument::Values(xs) => self.emit(f, label, Head::Specialize(xs), vec![h]),
                Argument::Evidence(arg, required) => {
                    let proof = self.check(f, arg, None, Some(&required))?;
                    self.emit(f, label, Head::ModusPonens, vec![h, proof])
                }
            }
        }
        Ok(h)
    }
}
