//! Application is elimination of a telescope. Its origin only decides
//! how to get the first derivation. No search is involved.
use super::{Frame, Head, Parameter, Parser, call_path, error, path};
use alaya::{Result, Term};
use syn::ExprCall;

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

impl<'a> Parser<'_, 'a> {
    pub(super) fn application(
        &mut self,
        f: &Frame<'a>,
        c: &ExprCall,
        preferred: Option<String>,
    ) -> Result<String> {
        let symbol = call_path(c)?;
        let name = path(symbol)?;
        let depth = f.values.vars.len();
        let args = c.args.iter().collect::<Vec<_>>();
        let assumption = if let Some(local) = f.premise(&name)? {
            Some(local)
        } else {
            self.ctx
                .facts
                .get(&name, depth)?
                .map(|p| (Head::LocalFact(name.clone()), p))
        };
        let (head, values, mut p) = if let Some((op, p)) = assumption {
            if !f.values.type_args(symbol)?.is_empty() {
                return Err(error(symbol, "a hypothesis is monomorphic"));
            }
            (op, vec![], p)
        } else {
            let schema = self.ctx.schema(symbol, depth)?.ok_or_else(|| {
                error(
                    c,
                    format!("unknown evidence operation or wrong arity {name}"),
                )
            })?;
            let instance = schema.apply(&f.values, symbol, &args)?;
            let crate::Invocation(id, types, values) = instance.invocation;
            let op = if schema.local {
                Head::LocalFact(id)
            } else {
                Head::Rule(id, types)
            };
            (op, values, instance.formula)
        };
        let mut h = self.emit(
            f,
            if args.is_empty() {
                preferred.clone()
            } else {
                None
            },
            head,
            vec![],
        );
        let n = values.len();
        if n > 0 {
            h = self.emit(
                f,
                if n == args.len() {
                    preferred.clone()
                } else {
                    None
                },
                Head::Specialize(values),
                vec![h],
            );
        }
        for (i, arg) in args.iter().enumerate().skip(n) {
            let label = if i + 1 == args.len() {
                preferred.clone()
            } else {
                None
            };
            if let Ok((a, body)) = p.bind("Forall") {
                let (_, value) = f.values.value(arg, Some(a))?;
                p = body.open(&value)?;
                h = self.emit(f, label, Head::Specialize(vec![value]), vec![h]);
            } else if let Ok((_, _, rest)) = p.binary_args("Imp") {
                p = rest.clone();
                let proof = self.expr(f, arg, None)?;
                h = self.emit(f, label, Head::ModusPonens, vec![h, proof]);
            } else {
                return Err(error(arg, format!("{name} takes no further arguments")));
            }
        }
        Ok(h)
    }
}
