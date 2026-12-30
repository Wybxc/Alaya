//! Shared surface of resource assertions. Only the host resolves a place,
//! chooses its interpretation and checks that the requested access is legal.
use syn::visit_mut::{self, VisitMut};
use syn::{Error, Expr, Ident, Pat, Result, UnOp};

pub enum Formula<'a> {
    Emp,
    Pure(Box<Expr>),
    Own(&'a Expr),
    PointsTo(&'a Expr, Box<Expr>),
    ExistsAt(&'a Expr, Box<Self>),
    Sep(Box<Self>, Box<Self>),
    Either(Box<Self>, Box<Self>),
}

fn head(e: &Expr) -> Option<(&Ident, Vec<&Expr>)> {
    let c = match e {
        Expr::Paren(p) => return head(&p.expr),
        Expr::Group(g) => return head(&g.expr),
        Expr::Call(c) if c.attrs.is_empty() => c,
        _ => return None,
    };
    let Expr::Path(f) = &*c.func else { return None };
    Some((
        f.path.get_ident().filter(|_| f.qself.is_none())?,
        c.args.iter().collect(),
    ))
}

/// A bound mathematical value is read from the current observation.
/// It cannot choose an address or be read in the entry snapshot.
#[derive(Clone, Default)]
struct Scope<'a>(Vec<(&'a Ident, &'a Expr)>);

impl<'a> Scope<'a> {
    fn place(&self, x: &'a Expr) -> Result<&'a Expr> {
        let mut base = x;
        loop {
            base = match base {
                Expr::Paren(p) => &p.expr,
                Expr::Group(g) => &g.expr,
                Expr::Field(f) => &f.base,
                Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => &u.expr,
                Expr::Path(p) if p.qself.is_none() && p.path.get_ident().is_some() => {
                    if self.0.iter().any(|(id, _)| p.path.is_ident(*id)) {
                        return Err(Error::new_spanned(x, "a bound value cannot select a field"));
                    }
                    return Ok(x);
                }
                _ => return Err(Error::new_spanned(x, "expected a Rust place")),
            };
        }
    }

    fn value(&self, e: &Expr) -> Result<Box<Expr>> {
        struct Substitute<'a, 's> {
            scope: &'s Scope<'a>,
            old: bool,
            result: Result<()>,
        }
        impl VisitMut for Substitute<'_, '_> {
            fn visit_expr_mut(&mut self, e: &mut Expr) {
                if let Expr::Path(p) = e
                    && let Some((_, value)) = self
                        .scope
                        .0
                        .iter()
                        .rev()
                        .find(|(id, _)| p.path.is_ident(*id))
                {
                    if self.old {
                        self.result = Err(Error::new_spanned(
                            e,
                            "a bound value is unavailable in old(...)",
                        ));
                    } else {
                        *e = (*value).clone();
                    }
                    return;
                }
                let old = self.old;
                self.old |= matches!(e,Expr::Call(c) if matches!(&*c.func,Expr::Path(p) if p.path.is_ident("old")));
                visit_mut::visit_expr_mut(self, e);
                self.old = old;
            }
        }
        let mut value = Box::new(e.clone());
        if !self.0.is_empty() {
            let mut pass = Substitute {
                scope: self,
                old: false,
                result: Ok(()),
            };
            pass.visit_expr_mut(&mut value);
            pass.result?;
        }
        Ok(value)
    }

    fn assertion(&self, e: &'a Expr) -> Result<Formula<'a>> {
        match self.read(e)? {
            Some(p) => Ok(p),
            None => Ok(Formula::Pure(self.value(e)?)),
        }
    }

    fn product(&self, args: &[&'a Expr]) -> Result<Formula<'a>> {
        let Some((last, rest)) = args.split_last() else {
            return Ok(Formula::Emp);
        };
        let mut p = self.assertion(last)?;
        for arg in rest.iter().rev() {
            p = Formula::Sep(Box::new(self.assertion(arg)?), Box::new(p));
        }
        Ok(p)
    }

    /// In `some_of(|v| sep(points_to(x,v), rest))` the first conjunct
    /// determines the witness uniquely. Preserve the binder in the IR.
    fn exists_at(&self, e: &'a Expr) -> Result<Formula<'a>> {
        let bad = || Error::new_spanned(e, "expected |v| sep(points_to(place, v), ...)");
        let Expr::Closure(c) = e else {
            return Err(bad());
        };
        if !c.attrs.is_empty()
            || c.asyncness.is_some()
            || c.capture.is_some()
            || c.movability.is_some()
            || c.constness.is_some()
            || c.lifetimes.is_some()
            || !matches!(c.output, syn::ReturnType::Default)
            || c.inputs.len() != 1
        {
            return Err(bad());
        }
        let Pat::Ident(v) = &c.inputs[0] else {
            return Err(bad());
        };
        if !v.attrs.is_empty() || v.mutability.is_some() || v.by_ref.is_some() || v.subpat.is_some()
        {
            return Err(bad());
        }
        let args = match head(&c.body) {
            Some((id, args)) if id == "sep" && args.len() >= 2 => args,
            _ => vec![&*c.body],
        };
        let (op, pair) = head(args[0]).ok_or_else(bad)?;
        let [x, Expr::Path(value)] = pair.as_slice() else {
            return Err(bad());
        };
        if op != "points_to"
            || !value.path.is_ident(&v.ident)
            || value.qself.is_some()
            || !value.attrs.is_empty()
        {
            return Err(bad());
        }
        let mut scope = self.clone();
        scope.0.push((&v.ident, x));
        let place = scope.place(x)?;
        Ok(Formula::ExistsAt(
            place,
            Box::new(scope.product(&args[1..])?),
        ))
    }

    fn read(&self, e: &'a Expr) -> Result<Option<Formula<'a>>> {
        use Formula::*;
        let Some((name, args)) = head(e) else {
            return Ok(None);
        };
        Ok(Some(match (name.to_string().as_str(), args.as_slice()) {
            ("emp", []) => Emp,
            ("pure", [p]) => Pure(self.value(p)?),
            ("own", [x]) => Own(self.place(x)?),
            ("points_to", [x, v]) => PointsTo(self.place(x)?, self.value(v)?),
            ("some_of", [f]) => self.exists_at(f)?,
            ("either", [l, r]) => {
                Either(Box::new(self.assertion(l)?), Box::new(self.assertion(r)?))
            }
            ("sep", [_, _, ..]) => self.product(&args)?,
            ("emp" | "pure" | "own" | "points_to" | "some_of" | "either" | "sep", _) => {
                return Err(Error::new_spanned(e, "wrong number of spatial operands"));
            }
            _ => return Ok(None),
        }))
    }
}

pub fn read(e: &Expr) -> Result<Option<Formula<'_>>> {
    Scope::default().read(e)
}

pub fn assertion(e: &Expr) -> Result<Formula<'_>> {
    Scope::default().assertion(e)
}
