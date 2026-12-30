//! A proof closure introduces the displayed quantifiers and premises
//! in order. Its binders never invoke a search for a premise or witness.
use super::{Frame, Head, Parameter, Parser, error, plain};
use crate::{Result, Term};
use syn::{ExprClosure, Pat, ReturnType};

pub(super) fn ordinary(c: &ExprClosure) -> bool {
    c.constness.is_none()
        && c.asyncness.is_none()
        && c.capture.is_none()
        && c.movability.is_none()
        && c.lifetimes.is_none()
        && matches!(c.output, ReturnType::Default)
}

impl<'a> Parser<'_, 'a> {
    fn parameter(&self, f: &Frame<'a>, input: &Pat, expected: &Parameter) -> Result<String> {
        crate::language::logic::unannotated_pat(input)?;
        if let Pat::Type(p) = input {
            let matches = match expected {
                Parameter::Arbitrary(t) => f.values.ty(&p.ty)? == *t,
                Parameter::Assume(q) => {
                    let Some(ty) = f.values.evidence_type(&p.ty)? else {
                        return Err(error(p, "expected a proof parameter"));
                    };
                    self.ctx
                        .facts
                        .agrees(f.values.vars.len(), 0, q, &ty.proposition())?
                }
            };
            if !matches {
                return Err(error(
                    p,
                    "binder annotation conflicts with the expected type",
                ));
            }
            plain(&p.pat)
        } else {
            plain(input)
        }
    }

    pub(super) fn closure(
        &mut self,
        f: &Frame<'a>,
        c: &ExprClosure,
        preferred: Option<String>,
        expected: Option<&Term>,
    ) -> Result<String> {
        if !ordinary(c) || c.inputs.is_empty() {
            return Err(error(
                c,
                "expected a plain proof closure with at least one binder",
            ));
        }
        let mut target =
            expected.ok_or_else(|| error(c, "annotate the expected proof function type"))?;
        if let Some(node) = self.entailment(f, c, preferred.clone(), target)? {
            return Ok(node);
        }
        let saved = self.frames.clone();
        let mut current = f.clone();
        let mut parents = vec![];
        for input in &c.inputs {
            let (parameter, body) = if let Ok((ty, p)) = target.bind("Forall") {
                (Parameter::Arbitrary(ty.clone()), p)
            } else if let Ok((_, premise, p)) = target.binary_args("Imp") {
                (Parameter::Assume(premise.clone()), p)
            } else {
                return Err(error(
                    input,
                    "expected a universal or implicational proof type",
                ));
            };
            let name = self.parameter(&current, input, &parameter)?;
            let child = self.bind(&current, name, parameter)?;
            parents.push(current);
            current = child;
            target = body;
        }
        let mut step = self.check(&current, &c.body, None, Some(target))?;
        for (i, parent) in parents.iter().enumerate().rev() {
            let name = if i == 0 { preferred.clone() } else { None };
            step = self.emit(parent, name, Head::Introduce, vec![step]);
        }
        self.frames = saved;
        Ok(step)
    }
}
