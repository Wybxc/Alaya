use crate::Result;
use serde::{Deserialize, Serialize};
use std::fmt;

tagged! {
    #[derive(Hash)]
    /// Explicit type arguments. Type variables have their own index space.
    pub enum Ty {
        "param" => Param(index: usize),
        "prop" => Prop,
        "con" => Con(id: String, args: Vec<Ty>),
        "arr" => Arrow(dom: Box<Ty>, cod: Box<Ty>),
    }
}

impl Ty {
    pub fn named(id: impl Into<String>) -> Self {
        Self::Con(id.into(), vec![])
    }
    pub fn nat() -> Self {
        Self::named("Nat")
    }
    pub fn int() -> Self {
        Self::named("Int")
    }
    pub fn bool() -> Self {
        Self::named("Bool")
    }
    pub fn list(t: Ty) -> Self {
        Self::Con("List".into(), vec![t])
    }
    pub fn arrow(self, cod: Ty) -> Self {
        Self::Arrow(Box::new(self), Box::new(cod))
    }

    pub fn instantiate(&self, args: &[Ty]) -> Result<Ty> {
        Ok(match self {
            Self::Prop => Self::Prop,
            Self::Param(i) => args
                .get(*i)
                .ok_or_else(|| format!("missing type argument {i}"))?
                .clone(),
            Self::Con(id, ts) => Self::Con(
                id.clone(),
                ts.iter()
                    .map(|t| t.instantiate(args))
                    .collect::<Result<_>>()?,
            ),
            Self::Arrow(a, b) => a.instantiate(args)?.arrow(b.instantiate(args)?),
        })
    }
}

tagged! {
    #[derive(Hash)]
    /// Syntax in the alaya/1 format. Index zero denotes the nearest binder.
    pub enum Term {
        "var" => Var(index: usize),
        "const" => Const(id: String, args: Vec<Ty>),
        "app" => App(function: Box<Term>, argument: Box<Term>),
        "lam" => Lam(domain: Ty, body: Box<Term>),
    }
}

impl Term {
    pub fn symbol(name: impl Into<String>) -> Self {
        Self::Const(name.into(), vec![])
    }
    pub fn poly(name: impl Into<String>, args: impl Into<Vec<Ty>>) -> Self {
        Self::Const(name.into(), args.into())
    }
    pub fn app(self, arg: Term) -> Self {
        Self::App(Box::new(self), Box::new(arg))
    }
    pub fn apps(self, args: impl IntoIterator<Item = Term>) -> Self {
        args.into_iter().fold(self, Self::app)
    }
    pub fn lam(a: Ty, b: Term) -> Self {
        Self::Lam(a, Box::new(b))
    }
    pub fn binary(id: &str, x: Term, y: Term) -> Self {
        Self::symbol(id).app(x).app(y)
    }
    pub fn eq(a: Ty, x: Term, y: Term) -> Self {
        Self::poly("Eq", [a]).app(x).app(y)
    }
    pub fn all(a: Ty, p: Term) -> Self {
        Self::poly("Forall", [a.clone()]).app(Self::lam(a, p))
    }
    pub fn exists(a: Ty, p: Term) -> Self {
        Self::poly("Exists", [a.clone()]).app(Self::lam(a, p))
    }
    pub fn imp(p: Term, q: Term) -> Self {
        Self::binary("Imp", p, q)
    }
    pub fn and(p: Term, q: Term) -> Self {
        Self::binary("And", p, q)
    }
    pub fn nil(a: Ty) -> Self {
        Self::poly("List.nil", [a])
    }
    pub fn cons(a: Ty, x: Term, xs: Term) -> Self {
        Self::poly("List.cons", [a]).app(x).app(xs)
    }
    pub fn append(a: Ty, xs: Term, ys: Term) -> Self {
        Self::poly("List.append", [a]).app(xs).app(ys)
    }

    /// Keep the successor equations for small numerals. Each additional
    /// digit in bijective base two contributes one unary application.
    /// For n > 0 the prefix is (n - 1) / 2 and the digit is 1 or 2.
    pub fn nat(n: u64) -> Self {
        if n <= 8 {
            return (0..n).fold(Self::symbol("Nat.zero"), |t, _| {
                Self::symbol("Nat.succ").app(t)
            });
        }
        let digit = if n.is_multiple_of(2) {
            "Nat.twicePlusTwo"
        } else {
            "Nat.twicePlusOne"
        };
        Self::symbol(digit).app(Self::nat((n - 1) / 2))
    }

    /// Recover a source numeral for diagnostics, without evaluating
    /// arbitrary arithmetic or trusting a literal supplied in an archive.
    pub fn numeral(&self) -> Option<i128> {
        fn natural(t: &Term) -> Option<u64> {
            match t {
                Term::Const(id, ts) if id == "Nat.zero" && ts.is_empty() => Some(0),
                Term::App(f, x) => {
                    let Term::Const(id, ts) = f.as_ref() else {
                        return None;
                    };
                    if !ts.is_empty() {
                        return None;
                    }
                    match id.as_str() {
                        "Nat.succ" => natural(x)?.checked_add(1),
                        "Nat.twicePlusTwo" => natural(x)?.checked_mul(2)?.checked_add(2),
                        "Nat.twicePlusOne" => natural(x)?.checked_mul(2)?.checked_add(1),
                        _ => None,
                    }
                }
                _ => None,
            }
        }
        if let Self::App(f, x) = self
            && let Self::Const(id, ts) = f.as_ref()
            && ts.is_empty()
        {
            match id.as_str() {
                "Int.ofNat" => return Some(i128::from(natural(x)?)),
                "Int.negSucc" => return Some(-1 - i128::from(natural(x)?)),
                _ => {}
            }
        }
        natural(self).map(i128::from)
    }

    pub fn int(n: i64) -> Self {
        if n < 0 {
            Self::symbol("Int.negSucc").app(Self::nat(n.unsigned_abs() - 1))
        } else {
            Self::symbol("Int.ofNat").app(Self::nat(n as u64))
        }
    }

    pub fn bind(&self, op: &str) -> Result<(&Ty, &Term)> {
        if let Self::App(f, x) = self
            && let Self::Const(id, ts) = f.as_ref()
            && let Self::Lam(a, b) = x.as_ref()
            && id == op
            && ts.as_slice() == std::slice::from_ref(a)
        {
            return Ok((a, b));
        }
        Err(format!("expected a {op} binder"))
    }

    pub fn binary_args(&self, op: &str) -> Result<(&[Ty], &Term, &Term)> {
        if let Self::App(f, y) = self
            && let Self::App(g, x) = f.as_ref()
            && let Self::Const(id, ts) = g.as_ref()
            && id == op
        {
            return Ok((ts, x, y));
        }
        Err(format!("expected a binary {op} application"))
    }

    pub fn equation(&self) -> Result<(&Ty, &Term, &Term)> {
        let (ts, x, y) = self.binary_args("Eq")?;
        let [ty] = ts else {
            return Err("equality requires one type".into());
        };
        Ok((ty, x, y))
    }

    pub fn instantiate(&self, args: &[Ty]) -> Result<Self> {
        Ok(match self {
            Self::Var(_) => self.clone(),
            Self::Const(id, ts) => Self::Const(
                id.clone(),
                ts.iter()
                    .map(|a| a.instantiate(args))
                    .collect::<Result<_>>()?,
            ),
            Self::App(f, x) => f.instantiate(args)?.app(x.instantiate(args)?),
            Self::Lam(a, t) => Self::lam(a.instantiate(args)?, t.instantiate(args)?),
        })
    }

    pub fn rename(
        &self,
        depth: usize,
        visit: &impl Fn(usize, usize) -> Result<Term>,
    ) -> Result<Self> {
        Ok(match self {
            Self::Var(i) if *i >= depth => visit(*i - depth, depth)?,
            Self::Var(_) | Self::Const(..) => self.clone(),
            Self::App(f, x) => f.rename(depth, visit)?.app(x.rename(depth, visit)?),
            Self::Lam(a, t) => Self::lam(a.clone(), t.rename(depth + 1, visit)?),
        })
    }

    pub fn shift(&self, count: usize) -> Result<Self> {
        self.rename(0, &|i, depth| {
            (i + depth)
                .checked_add(count)
                .map(Self::Var)
                .ok_or_else(|| "variable index overflow".into())
        })
    }

    /// Open one binder, avoiding capture by any nested lambdas.
    pub fn open(&self, arg: &Term) -> Result<Self> {
        self.rename(0, &|i, depth| {
            if i == 0 {
                arg.shift(depth)
            } else {
                Ok(Self::Var(i - 1 + depth))
            }
        })
    }

    pub fn specialize(&self, args: &[Term]) -> Result<Self> {
        args.iter()
            .try_fold(self.clone(), |p, x| p.bind("Forall")?.1.open(x))
    }

    /// One leftmost outermost beta step, including below binders.
    fn reduce(&self) -> Result<Option<Term>> {
        match self {
            Self::App(f, x) => {
                if let Self::Lam(_, body) = f.as_ref() {
                    return Ok(Some(body.open(x)?));
                }
                if let Some(g) = f.reduce()? {
                    return Ok(Some(g.app((**x).clone())));
                }
                Ok(x.reduce()?.map(|y| (**f).clone().app(y)))
            }
            Self::Lam(a, t) => Ok(t.reduce()?.map(|u| Self::lam(a.clone(), u))),
            _ => Ok(None),
        }
    }

    pub fn normal(&self) -> Result<Term> {
        let mut t = self.clone();
        for _ in 0..crate::BETA_FUEL {
            let Some(next) = t.reduce()? else {
                return Ok(t);
            };
            t = next;
        }
        if t.reduce()?.is_none() {
            Ok(t)
        } else {
            Err("beta reduction limit reached".into())
        }
    }

    pub fn encode(&self, params: usize) -> serde_json::Result<String> {
        serde_json::to_string(&("alaya/1", params, self))
    }

    pub fn decode(s: &str) -> Result<(usize, Self)> {
        let (format, n, t): (String, usize, Self) =
            serde_json::from_str(s).map_err(|e| e.to_string())?;
        if format != "alaya/1" {
            return Err(format!("unsupported term format {format}"));
        }
        Ok((n, t))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
#[serde(rename_all = "lowercase")]
pub enum Transparency {
    #[default]
    Transparent,
    Opaque,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Definition {
    pub id: String,
    pub params: usize,
    pub args: Vec<Ty>,
    pub result: Ty,
    pub body: Term,
    pub transparency: Transparency,
}

impl Definition {
    pub fn new(
        id: impl Into<String>,
        params: usize,
        args: Vec<Ty>,
        result: Ty,
        body: Term,
    ) -> Self {
        Self {
            id: id.into(),
            params,
            args,
            result,
            body,
            transparency: Transparency::Transparent,
        }
    }
    pub fn ty(&self) -> Ty {
        self.args
            .iter()
            .rev()
            .fold(self.result.clone(), |b, a| a.clone().arrow(b))
    }
    pub fn call(&self, types: impl Into<Vec<Ty>>, args: impl IntoIterator<Item = Term>) -> Term {
        Term::poly(&self.id, types).apps(args)
    }
    pub fn unfold(&self, t: &Term) -> Result<Term> {
        let mut head = t;
        let mut args = vec![];
        while let Term::App(f, x) = head {
            args.push(x.as_ref());
            head = f;
        }
        let Term::Const(id, ts) = head else {
            return Err("expected a named call".into());
        };
        if id != &self.id || ts.len() != self.params || args.len() != self.args.len() {
            return Err(format!("wrong call to {}", self.id));
        }
        // Simultaneous substitution avoids capturing arguments of multi-argument calls.
        self.body.instantiate(ts)?.rename(0, &|i, depth| {
            args.get(i)
                .ok_or_else(|| format!("unbound variable {i}"))?
                .shift(depth)
        })
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Ty::Prop => f.write_str("Prop"),
            Ty::Param(i) if *i < 26 => write!(f, "{}", (b'A' + *i as u8) as char),
            Ty::Param(i) => write!(f, "T{i}"),
            Ty::Con(id, ts) if ts.is_empty() => f.write_str(id),
            Ty::Con(id, ts) => write!(
                f,
                "{id}<{}>",
                ts.iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Ty::Arrow(a, b) if matches!(**a, Ty::Arrow(..)) => write!(f, "({a}) → {b}"),
            Ty::Arrow(a, b) => write!(f, "{a} → {b}"),
        }
    }
}
