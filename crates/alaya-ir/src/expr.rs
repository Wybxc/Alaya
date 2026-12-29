//! Author-facing expressions use stable names. Indices exist only after
//! lowering an expression in the particular context where it is used.
use crate::{Catalog, Result, Term, Ty};
use std::sync::atomic::{AtomicU64, Ordering};

/// A handle to a mathematical variable, independent of the current binder depth.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Local(u64);

#[derive(Clone, Debug)]
pub struct Expr(Node);

#[derive(Clone, Debug)]
enum Node {
    Local(Local),
    Const(String),
    Defined(Box<Result<crate::Definition>>),
    Typed(String, Vec<Ty>),
    App(Box<Expr>, Box<Expr>),
    Lam(Local, Ty, Box<Expr>),
    Literal(Term),
}

impl From<Local> for Expr {
    fn from(x: Local) -> Self {
        Self(Node::Local(x))
    }
}

impl From<&Local> for Expr {
    fn from(x: &Local) -> Self {
        (*x).into()
    }
}

impl From<&Expr> for Expr {
    fn from(t: &Expr) -> Self {
        t.clone()
    }
}

impl Local {
    pub fn fresh() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        Self(NEXT.fetch_add(1, Ordering::Relaxed))
    }

    pub fn at(self, x: impl Into<Expr>) -> Expr {
        Expr::from(self).at(x)
    }
}

impl Expr {
    pub fn at(self, x: impl Into<Expr>) -> Self {
        Self(Node::App(Box::new(self), Box::new(x.into())))
    }
}

pub fn defined(f: Result<crate::Definition>) -> Expr {
    Expr(Node::Defined(Box::new(f)))
}
pub fn typed(id: impl Into<String>, ts: impl Into<Vec<Ty>>) -> Expr {
    Expr(Node::Typed(id.into(), ts.into()))
}
pub fn constant(id: impl Into<String>) -> Expr {
    Expr(Node::Const(id.into()))
}
pub fn call<const N: usize>(id: impl Into<String>, args: [Expr; N]) -> Expr {
    args.into_iter().fold(constant(id), Expr::at)
}
pub fn nat(value: u64) -> Expr {
    Expr(Node::Literal(Term::nat(value)))
}
pub fn int(value: i64) -> Expr {
    Expr(Node::Literal(Term::int(value)))
}
pub fn eq(x: impl Into<Expr>, y: impl Into<Expr>) -> Expr {
    call("Eq", [x.into(), y.into()])
}
pub fn implies(x: impl Into<Expr>, y: impl Into<Expr>) -> Expr {
    call("Imp", [x.into(), y.into()])
}
pub fn lambda(a: Ty, f: impl FnOnce(Local) -> Expr) -> Expr {
    let x = Local::fresh();
    Expr(Node::Lam(x, a, Box::new(f(x))))
}
pub fn forall(a: Ty, f: impl FnOnce(Local) -> Expr) -> Expr {
    constant("Forall").at(lambda(a, f))
}
pub fn exists(a: Ty, f: impl FnOnce(Local) -> Expr) -> Expr {
    constant("Exists").at(lambda(a, f))
}
pub fn nil() -> Expr {
    constant("List.nil")
}
pub fn cons(x: impl Into<Expr>, xs: impl Into<Expr>) -> Expr {
    call("List.cons", [x.into(), xs.into()])
}
pub fn append(xs: impl Into<Expr>, ys: impl Into<Expr>) -> Expr {
    call("List.append", [xs.into(), ys.into()])
}
pub fn map(f: impl Into<Expr>, xs: impl Into<Expr>) -> Expr {
    call("List.map", [f.into(), xs.into()])
}

// Parameters below 'rigid' belong to the claim. Higher indices are local
// metavariables. No unsolved variable can cross the boundary into a Term.
struct Infer<'a> {
    db: &'a Catalog,
    rigid: usize,
    locals: Vec<(Local, Ty)>,
    holes: Vec<Option<Ty>>,
}

impl Infer<'_> {
    fn fresh(&mut self) -> Ty {
        let x = Ty::Param(self.rigid + self.holes.len());
        self.holes.push(None);
        x
    }
    fn resolve(&self, t: &Ty) -> Ty {
        match t {
            Ty::Param(i) if *i >= self.rigid => self.holes[*i - self.rigid]
                .as_ref()
                .map_or_else(|| t.clone(), |x| self.resolve(x)),
            Ty::Arrow(a, b) => self.resolve(a).arrow(self.resolve(b)),
            Ty::Con(id, ts) => Ty::Con(id.clone(), ts.iter().map(|x| self.resolve(x)).collect()),
            _ => t.clone(),
        }
    }
    fn occurs(id: usize, t: &Ty) -> bool {
        match t {
            Ty::Param(i) => *i == id,
            Ty::Arrow(a, b) => Self::occurs(id, a) || Self::occurs(id, b),
            Ty::Con(_, ts) => ts.iter().any(|x| Self::occurs(id, x)),
            Ty::Prop => false,
        }
    }
    fn unify(&mut self, a: &Ty, b: &Ty) -> Result<()> {
        let (a, b) = (self.resolve(a), self.resolve(b));
        if a == b {
            return Ok(());
        }
        match (&a, &b) {
            (t, Ty::Param(i)) if *i >= self.rigid && !Self::occurs(*i, t) => {
                self.holes[*i - self.rigid] = Some(t.clone());
                Ok(())
            }
            (Ty::Param(i), t) if *i >= self.rigid && !Self::occurs(*i, t) => {
                self.holes[*i - self.rigid] = Some(t.clone());
                Ok(())
            }
            (Ty::Arrow(a, b), Ty::Arrow(x, y)) => {
                self.unify(a, x)?;
                self.unify(b, y)
            }
            (Ty::Con(f, xs), Ty::Con(g, ys)) if f == g && xs.len() == ys.len() => {
                xs.iter().zip(ys).try_for_each(|(x, y)| self.unify(x, y))
            }
            _ => Err(format!("type mismatch between {a} and {b}")),
        }
    }

    fn visit(&mut self, t: &Expr) -> Result<(Term, Ty)> {
        match &t.0 {
            Node::Local(x) => self
                .locals
                .iter()
                .rev()
                .enumerate()
                .find_map(|(i, (id, ty))| (x == id).then(|| (Term::Var(i), ty.clone())))
                .ok_or_else(|| "variable is not in scope".into()),
            Node::Defined(f) => {
                let f = f.as_ref().as_ref().map_err(Clone::clone)?;
                let ts: Vec<Ty> = (0..f.params).map(|_| self.fresh()).collect();
                let result = f.ty().instantiate(&ts)?;
                Ok((Term::poly(&f.id, ts), result))
            }
            Node::Typed(id, ts) => {
                let t = Term::poly(id, ts.clone());
                let ty = self.db.infer(self.rigid, &[], &t)?;
                Ok((t, ty))
            }
            Node::Const(id) => {
                let c = self
                    .db
                    .constants
                    .iter()
                    .find(|c| c.id == *id)
                    .ok_or_else(|| format!("unknown constant {id}"))?;
                let ts: Vec<Ty> = (0..c.params).map(|_| self.fresh()).collect();
                let ty = c.ty.instantiate(&ts)?;
                Ok((Term::poly(id, ts), ty))
            }
            Node::App(f, x) => {
                let (f, a) = self.visit(f)?;
                let (x, b) = self.visit(x)?;
                let result = self.fresh();
                self.unify(&a, &b.arrow(result.clone()))?;
                Ok((f.app(x), result))
            }
            Node::Lam(x, a, b) => {
                self.db.check_type(self.rigid, a)?;
                self.locals.push((*x, a.clone()));
                let (body, ty) = self.visit(b)?;
                self.locals.pop();
                Ok((Term::lam(a.clone(), body), a.clone().arrow(ty)))
            }
            Node::Literal(x) => Ok((x.clone(), self.db.infer(self.rigid, &[], x)?)),
        }
    }
}

impl Expr {
    /// Variables are passed in binding order, outermost first.
    pub fn lower(
        &self,
        db: &Catalog,
        params: usize,
        locals: impl IntoIterator<Item = (Local, Ty)>,
        expected: Option<&Ty>,
    ) -> Result<Term> {
        let mut inf = Infer {
            db,
            rigid: params,
            holes: vec![],
            locals: locals.into_iter().collect(),
        };
        let (raw, result) = inf.visit(self)?;
        if let Some(ty) = expected {
            inf.unify(ty, &result)?;
        }
        let mut ts = vec![];
        for i in 0..inf.rigid + inf.holes.len() {
            let ty = inf.resolve(&Ty::Param(i));
            if matches!(ty, Ty::Param(k) if k >= inf.rigid) {
                return Err(format!(
                    "cannot infer type argument {} from this expression",
                    i - inf.rigid + 1
                ));
            }
            ts.push(ty);
        }
        raw.instantiate(&ts)
    }
}
