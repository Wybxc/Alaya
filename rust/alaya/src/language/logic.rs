//! Lower mathematical Rust expressions through Alaya's own term elaborator.
//! Source names are resolved only against lexical binders and the given profile.
use crate::language::{Profile, Site};
use crate::{Declaration, Expr, Local, Result, Term, Ty, constant, eq, int, lambda, nat, typed};
use syn::{
    BinOp, Expr as E, GenericArgument, Lit, Pat, Path, PathArguments, ReturnType, Type,
    spanned::Spanned, visit::Visit,
};

/// Change only slots outside the fixed prefix. A term binder always
/// extends that prefix. Used in both directions across a lexical scope.
pub(crate) fn reindex(
    t: &Term,
    keep: usize,
    change: &impl Fn(usize, usize) -> Result<usize>,
) -> Result<Term> {
    Ok(match t {
        Term::Var(i) if *i >= keep => Term::Var(change(*i, keep)?),
        Term::App(f, x) => reindex(f, keep, change)?.app(reindex(x, keep, change)?),
        Term::Lam(a, b) => Term::lam(a.clone(), reindex(b, keep + 1, change)?),
        _ => t.clone(),
    })
}

pub fn site(x: &impl Spanned) -> Site {
    let loc = x.span().start();
    (loc.line, loc.column + 1)
}

pub fn error(x: &impl Spanned, msg: impl std::fmt::Display) -> String {
    let (line, col) = site(x);
    format!("{line}:{col}: {msg}")
}

// Only proof-program positions that actually consume a policy may
// carry attributes. In particular syn can attach the annotation on a
// tail expression to its left operand. Reject it rather than silently
// elaborating a request for the solver.
#[derive(Default)]
struct Attributes(Option<String>, bool);

impl<'ast> Visit<'ast> for Attributes {
    fn visit_expr(&mut self, e: &'ast E) {
        // Structured expressions validate their own statements and
        // arm attributes when they enter a fresh program scope.
        if !(self.1 && matches!(e, E::Block(_) | E::Match(_) | E::If(_))) {
            syn::visit::visit_expr(self, e);
        }
    }
    fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
        self.0.get_or_insert_with(|| {
            error(
                attr,
                "misplaced attribute: annotate a proof step or explicit return",
            )
        });
    }
}

impl Attributes {
    fn finish(self) -> Result<()> {
        self.0.map_or(Ok(()), Err)
    }
}

pub fn evidence_attributes(expr: &E) -> Result<()> {
    let mut check = Attributes(None, true);
    check.visit_expr(expr);
    check.finish()
}

pub fn unannotated(expr: &E) -> Result<()> {
    let mut check = Attributes::default();
    check.visit_expr(expr);
    check.finish()
}

pub fn unannotated_type(ty: &Type) -> Result<()> {
    let mut check = Attributes::default();
    check.visit_type(ty);
    check.finish()
}

pub fn unannotated_pat(pat: &Pat) -> Result<()> {
    let mut check = Attributes::default();
    check.visit_pat(pat);
    check.finish()
}

pub fn path(p: &Path) -> Result<String> {
    let mut segments = vec![];
    for segment in &p.segments {
        if !segment.arguments.is_empty() && p.segments.last() != Some(segment) {
            return Err(error(segment, "place type arguments on the final name"));
        }
        segments.push(segment.ident.to_string());
    }
    Ok(segments.join("."))
}

pub(crate) fn constructor_path(id: &str) -> (Option<&str>, &str) {
    match id.rsplit_once('.') {
        Some((family, label)) => (Some(family), label),
        None => (None, id),
    }
}

pub fn plain(p: &Pat) -> Result<String> {
    unannotated_pat(p)?;
    match p {
        Pat::Ident(i) if i.by_ref.is_none() && i.mutability.is_none() && i.subpat.is_none() => {
            Ok(i.ident.to_string())
        }
        _ => Err(error(p, "expected an immutable binding")),
    }
}

pub fn unique<'a>(id: &str, candidates: impl Iterator<Item = &'a str>) -> Result<Option<String>> {
    let mut matches = Vec::new();
    for s in candidates {
        if s == id {
            return Ok(Some(s.to_owned()));
        }
        if s.rsplit(['.', ':']).next() == Some(id) {
            matches.push(s);
        }
    }
    match matches.as_slice() {
        [] => Ok(None),
        [s] => Ok(Some((*s).to_owned())),
        _ => Err(format!("ambiguous {id}, qualify one of {matches:?}")),
    }
}

#[derive(Clone)]
pub struct Scope<'a> {
    pub profile: &'a Profile,
    pub params: Vec<String>,
    pub vars: Vec<(String, Ty)>,
}

// A single foreign identifier can be escaped without introducing a
// general deserializer for proof or term trees.
struct Symbol {
    id: syn::LitStr,
    args: Vec<Type>,
}

impl syn::parse::Parse for Symbol {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let id = input.parse()?;
        let mut args = vec![];
        while !input.is_empty() {
            input.parse::<syn::Token![,]>()?;
            args.push(input.parse()?);
        }
        Ok(Self { id, args })
    }
}

type Vars = [(String, Ty, Local)];

impl Scope<'_> {
    fn symbol(&self, m: &syn::Macro) -> Result<(String, Vec<Ty>)> {
        let symbol: Symbol = m.parse_body().map_err(crate::language::lower::message)?;
        Ok((
            symbol.id.value(),
            symbol
                .args
                .iter()
                .map(|t| self.ty(t))
                .collect::<Result<_>>()?,
        ))
    }

    pub fn push(&mut self, name: String, ty: Ty) -> Result<()> {
        if !name.is_empty() && self.vars.iter().any(|(n, _)| n == &name) {
            return Err(format!("duplicate binding {name}"));
        }
        self.vars.push((name, ty));
        Ok(())
    }

    pub fn type_args(&self, p: &Path) -> Result<Vec<Ty>> {
        match &p.segments.last().ok_or("missing name")?.arguments {
            PathArguments::None => Ok(vec![]),
            PathArguments::AngleBracketed(a) => a
                .args
                .iter()
                .map(|g| match g {
                    GenericArgument::Type(t) => self.ty(t),
                    _ => Err(error(g, "expected a type argument")),
                })
                .collect(),
            _ => Err(error(p, "use fn(T) -> U for functions")),
        }
    }

    pub fn ty(&self, t: &Type) -> Result<Ty> {
        let mut check = Attributes::default();
        check.visit_type(t);
        check.finish()?;
        let ty = match t {
            Type::Macro(m) if m.mac.path.is_ident("type_symbol") => {
                let (id, ts) = self.symbol(&m.mac)?;
                Ty::Con(id, ts)
            }
            Type::Paren(p) => return self.ty(&p.elem),
            Type::Path(p) if p.qself.is_none() => {
                let id = path(&p.path)?;
                let ts = self.type_args(&p.path)?;
                match self.params.iter().position(|n| n == &id) {
                    Some(i) if ts.is_empty() => Ty::Param(i),
                    None if id == "Prop" && ts.is_empty() => Ty::Prop,
                    _ => Ty::Con(id, ts),
                }
            }
            Type::BareFn(f)
                if f.abi.is_none()
                    && f.unsafety.is_none()
                    && f.lifetimes.is_none()
                    && f.variadic.is_none()
                    && !f.inputs.is_empty() =>
            {
                let ReturnType::Type(_, cod) = &f.output else {
                    return Err(error(t, "missing mathematical return type"));
                };
                let mut ty = self.ty(cod)?;
                for p in f.inputs.iter().rev() {
                    ty = self.ty(&p.ty)?.arrow(ty);
                }
                ty
            }
            _ => return Err(error(t, "expected a logical type")),
        };
        self.profile
            .catalog
            .check_type(self.params.len(), &ty)
            .map_err(|e| error(t, e))?;
        Ok(ty)
    }

    fn constant_id(&self, p: &Path) -> Result<String> {
        let id = path(p)?;
        let constants = &self.profile.catalog.constants;
        let mut found = unique(&id, constants.iter().map(|v| v.id.as_str()))?;
        // Use the same constructor in patterns and terms. A label only
        // resolves a name. Its type and arity come from the signature.
        let (owner, label) = constructor_path(&id);
        for family in &self.profile.families {
            if owner.is_some_and(|name| name != family.id) {
                continue;
            }
            for case in family.cases.iter().filter(|c| c.label == label) {
                if !constants.iter().any(|c| c.id == case.id) {
                    return Err(error(p, "missing constructor signature"));
                }
                if let Some(other) = &found
                    && other != &case.id
                {
                    return Err(error(
                        p,
                        format!(
                            "ambiguous constructor {id}: {other} or {}, qualify the name",
                            case.id
                        ),
                    ));
                }
                found = Some(case.id.clone());
            }
        }
        found.ok_or_else(|| error(p, format!("scope: unknown value {id}")))
    }

    // Bidirectional hints disambiguate operators and closure domains.
    // The Alaya checker infers and checks the completed application.
    fn hint(&self, e: &E, vars: &Vars) -> Option<Ty> {
        match e {
            E::Path(p) => {
                if let Some((_, t, _)) = vars.iter().rev().find(|v| p.path.is_ident(&v.0)) {
                    return Some(t.clone());
                }
                let id = self.constant_id(&p.path).ok()?;
                let c = self.profile.catalog.constants.iter().find(|c| c.id == id)?;
                let ts = self.type_args(&p.path).ok()?;
                if ts.is_empty() {
                    Some(c.ty.clone())
                } else {
                    c.ty.instantiate(&ts).ok()
                }
            }
            E::Call(c) => {
                let mut t = self.hint(&c.func, vars)?;
                for _ in &c.args {
                    let Ty::Arrow(_, cod) = t else { return None };
                    t = *cod;
                }
                Some(t)
            }
            E::Paren(p) => self.hint(&p.expr, vars),
            E::Binary(b) if matches!(b.op, BinOp::Add(_) | BinOp::Mul(_)) => self
                .hint(&b.left, vars)
                .or_else(|| self.hint(&b.right, vars)),
            E::Binary(_) => Some(Ty::Prop),
            E::Lit(x) if matches!(x.lit, Lit::Bool(_)) => Some(Ty::bool()),
            _ => None,
        }
    }

    fn expr(&self, e: &E, expected: Option<&Ty>, vars: &Vars) -> Result<Expr> {
        match e {
            E::Macro(m) if m.mac.path.is_ident("symbol") => {
                let (id, ts) = self.symbol(&m.mac)?;
                Ok(typed(id, ts))
            }
            E::Paren(p) => self.expr(&p.expr, expected, vars),
            E::Path(p) if p.qself.is_none() => {
                if let Some((_, _, x)) = vars.iter().rev().find(|v| p.path.is_ident(&v.0)) {
                    return Ok((*x).into());
                }
                let id = self.constant_id(&p.path)?;
                let args = self.type_args(&p.path)?;
                Ok(if args.is_empty() {
                    constant(id)
                } else {
                    typed(id, args)
                })
            }
            E::Call(c) => {
                let mut f = self.expr(&c.func, None, vars)?;
                let mut t = self.hint(&c.func, vars);
                for arg in &c.args {
                    let dom = match t.take() {
                        Some(Ty::Arrow(a, b)) => {
                            t = Some(*b);
                            Some(*a)
                        }
                        _ => None,
                    };
                    f = f.at(self.expr(arg, dom.as_ref(), vars)?);
                }
                Ok(f)
            }
            E::Closure(c)
                if c.inputs.len() == 1
                    && c.constness.is_none()
                    && c.asyncness.is_none()
                    && c.capture.is_none()
                    && c.movability.is_none()
                    && c.lifetimes.is_none()
                    && matches!(c.output, ReturnType::Default) =>
            {
                let (dom, cod) = match expected {
                    Some(Ty::Arrow(a, b)) => (Some(a.as_ref()), Some(b.as_ref())),
                    _ => (None, None),
                };
                let (name, ty) = match &c.inputs[0] {
                    Pat::Type(p) => (plain(&p.pat)?, self.ty(&p.ty)?),
                    p => (
                        plain(p)?,
                        dom.cloned()
                            .ok_or_else(|| error(p, "annotate the lambda binder"))?,
                    ),
                };
                let mut failed = None;
                let value = lambda(ty.clone(), |x| {
                    let mut nested = vars.to_vec();
                    nested.push((name, ty, x));
                    self.expr(&c.body, cod, &nested).unwrap_or_else(|e| {
                        failed = Some(e);
                        constant("True")
                    })
                });
                if let Some(e) = failed {
                    Err(e)
                } else {
                    Ok(value)
                }
            }
            E::Lit(x) => match &x.lit {
                Lit::Bool(b) => Ok(constant(format!("Bool.{}", b.value))),
                Lit::Int(n) if n.suffix().is_empty() => {
                    if expected == Some(&Ty::int()) {
                        Ok(int(n.base10_parse().map_err(|e| error(n, e))?))
                    } else {
                        Ok(nat(n.base10_parse().map_err(|e| error(n, e))?))
                    }
                }
                _ => Err(error(x, "expected an unsuffixed mathematical literal")),
            },
            E::Binary(b) => {
                let ty = self
                    .hint(&b.left, vars)
                    .or_else(|| self.hint(&b.right, vars))
                    .or_else(|| expected.cloned());
                let lhs = self.expr(&b.left, ty.as_ref(), vars)?;
                let rhs = self.expr(&b.right, ty.as_ref(), vars)?;
                let id = match b.op {
                    BinOp::Eq(_) => return Ok(eq(lhs, rhs)),
                    BinOp::And(_) => "And".to_owned(),
                    BinOp::Or(_) => "Or".to_owned(),
                    _ => {
                        let Some(Ty::Con(t, _)) = ty else {
                            return Err(error(b, "ambiguous operator"));
                        };
                        let op = match b.op {
                            BinOp::Add(_) => "add",
                            BinOp::Mul(_) => "mul",
                            BinOp::Le(_) => "le",
                            BinOp::Lt(_) => "lt",
                            _ => return Err(error(b, "unsupported operator")),
                        };
                        format!("{t}.{op}")
                    }
                };
                Ok(constant(id).at(lhs).at(rhs))
            }
            _ => Err(error(e, "unsupported logical expression")),
        }
    }

    pub fn value(&self, e: &E, expected: Option<&Ty>) -> Result<(Ty, Term)> {
        unannotated(e)?;
        let mut d = Declaration::new("expression", self.params.len());
        let vars = self
            .vars
            .iter()
            .map(|(n, t)| (n.clone(), t.clone(), d.bind(n, t.clone())))
            .collect::<Vec<_>>();
        let x = self.expr(e, expected, &vars)?;
        if let Some(ty) = expected {
            let body = d
                .define(&self.profile.catalog, ty.clone(), x)
                .map_err(|m| error(e, m))?
                .body;
            Ok((ty.clone(), body))
        } else {
            // Infer the type from a polymorphic equality, then retain only its operand.
            let typed = d
                .define(&self.profile.catalog, Ty::Prop, eq(&x, &x))
                .map_err(|m| error(e, m))?;
            let (ty, term, _) = typed.body.equation()?;
            Ok((ty.clone(), term.clone()))
        }
    }

    pub fn prop(&self, e: &E) -> Result<Term> {
        self.value(e, Some(&Ty::Prop)).map(|(_, v)| v)
    }
}
