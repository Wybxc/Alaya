use super::*;
use proc_macro2::{Group, Punct, Spacing, TokenTree};
use std::collections::BTreeMap;
use syn::{BinOp, Expr, GenericArgument, PathArguments, UnOp};

#[derive(Debug, Copy, Clone, Default, PartialEq, Eq)]
pub enum Hint {
    Nat,
    Int,
    List,
    Bool,
    Prop,
    #[default]
    Other,
}

pub fn hint_ty(a: &Type) -> Hint {
    match a {
        Type::Path(p) => match p.path.segments.last().unwrap().ident.to_string().as_str() {
            "Int" => Hint::Int,
            "Nat" => Hint::Nat,
            "List" => Hint::List,
            "Bool" => Hint::Bool,
            "Prop" => Hint::Prop,
            _ => Hint::Other,
        },
        _ => Hint::Other,
    }
}

#[derive(Clone)]
pub struct Context {
    pub name: Ident,
    pub types: Vec<Ident>,
    pub custom: bool,
    pub vars: BTreeMap<String, Hint>,
}

impl Context {
    pub fn new(name: Ident) -> Self {
        Self {
            name,
            types: vec![],
            vars: BTreeMap::new(),
            custom: false,
        }
    }
    pub fn insert(&mut self, x: &Ident, a: Hint) {
        self.vars.insert(x.to_string(), a);
    }

    pub fn ty(&self, a: &Type) -> Result<Tokens> {
        let span = a.span();
        match a {
            Type::Paren(p) => self.ty(&p.elem),
            Type::BareFn(f)
                if f.unsafety.is_none()
                    && f.abi.is_none()
                    && f.variadic.is_none()
                    && !f.inputs.is_empty() =>
            {
                let ReturnType::Type(_, out) = &f.output else {
                    return Err(Error::new_spanned(f, "give a mathematical result type"));
                };
                let mut ty = self.ty(out)?;
                for x in f.inputs.iter().rev() {
                    let dom = self.ty(&x.ty)?;
                    ty = quote_spanned!(span=> #dom.arrow(#ty));
                }
                Ok(ty)
            }
            Type::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                let seg = p.path.segments.first().unwrap();
                let name = &seg.ident;
                let args = self.type_args(&seg.arguments)?;
                if name == "List" && args.len() == 1 {
                    let t = &args[0];
                    return Ok(quote_spanned!(span=>::alaya::Ty::list(#t)));
                }
                if self.custom && name != "Prop" && !self.types.contains(name) {
                    return Ok(
                        quote_spanned!(span=>::alaya::Ty::Con(stringify!(#name).into(),vec![#(#args),*])),
                    );
                }
                if !args.is_empty() {
                    return Err(Error::new_spanned(
                        &seg.arguments,
                        "unexpected type arguments",
                    ));
                }
                if let Some(i) = self.types.iter().position(|n| n == name) {
                    return Ok(quote_spanned!(span=>::alaya::Ty::Param(#i)));
                }
                match name.to_string().as_str() {
                    "Prop" => Ok(quote_spanned!(span=>::alaya::Ty::Prop)),
                    "Nat" | "Int" | "Bool" => {
                        Ok(quote_spanned!(span=>::alaya::Ty::named(stringify!(#name))))
                    }
                    _ => Err(Error::new_spanned(
                        a,
                        "unknown mathematical type. Use Nat, Int, Prop, Bool, List<T>, a function type or a type parameter",
                    )),
                }
            }
            _ => Err(Error::new_spanned(a, "unsupported mathematical type")),
        }
    }

    fn type_args(&self, p: &PathArguments) -> Result<Vec<Tokens>> {
        match p {
            PathArguments::None => Ok(vec![]),
            PathArguments::AngleBracketed(a) => a
                .args
                .iter()
                .map(|t| match t {
                    GenericArgument::Type(x) => self.ty(x),
                    _ => Err(Error::new_spanned(t, "expected a type argument")),
                })
                .collect(),
            _ => Err(Error::new_spanned(
                p,
                "use fn(A) -> B for a mathematical function",
            )),
        }
    }

    // These tokens only occur inside an attribute or proof macro. Preserve the
    // original spans. Module paths such as List::append are left untouched.
    fn notation(&self, t: Tokens) -> Tokens {
        let tokens: Vec<_> = t.into_iter().collect();
        let mut out = Tokens::new();
        let mut i = 0;
        while i < tokens.len() {
            let item = &tokens[i];
            let double = |c| {
                matches!(item,TokenTree::Punct(p) if p.as_char()==c)
                    && matches!(tokens.get(i+1),Some(TokenTree::Punct(p)) if p.as_char()==c)
            };
            let cons = double(':')
                && i > 0
                && matches!(&tokens[i-1],TokenTree::Ident(x) if self.vars.contains_key(&x.to_string()));
            let token = if double('+') || cons {
                let mut op = Punct::new(if cons { '|' } else { '^' }, Spacing::Alone);
                op.set_span(item.span());
                i += 1;
                TokenTree::Punct(op)
            } else if let TokenTree::Group(g) = item {
                let mut new = Group::new(g.delimiter(), self.notation(g.stream()));
                new.set_span(g.span());
                TokenTree::Group(new)
            } else {
                item.clone()
            };
            out.extend([token]);
            i += 1;
        }
        out
    }
    pub fn parse(&self, ts: Tokens) -> Result<Expr> {
        syn::parse2(self.notation(ts))
    }

    pub fn hint(&self, e: &Expr) -> Hint {
        match e {
            Expr::Path(x) => x
                .path
                .get_ident()
                .and_then(|n| self.vars.get(&n.to_string()))
                .copied()
                .unwrap_or_default(),
            Expr::Paren(p) => self.hint(&p.expr),
            Expr::Unary(u) if matches!(u.op, UnOp::Neg(_)) => Hint::Int,
            Expr::Lit(l) => match &l.lit {
                syn::Lit::Int(n) if n.suffix() == "i64" => Hint::Int,
                syn::Lit::Int(n) if n.suffix() == "u64" => Hint::Nat,
                syn::Lit::Bool(_) => Hint::Bool,
                _ => Hint::Other,
            },
            Expr::Binary(b) => match b.op {
                BinOp::Eq(_)
                | BinOp::And(_)
                | BinOp::Le(_)
                | BinOp::Lt(_)
                | BinOp::Gt(_)
                | BinOp::Ge(_) => Hint::Prop,
                BinOp::BitXor(_) | BinOp::BitOr(_) => Hint::List,
                _ => [self.hint(&b.left), self.hint(&b.right)]
                    .into_iter()
                    .find(|h| *h != Hint::Other)
                    .unwrap_or_default(),
            },
            _ => Hint::Other,
        }
    }

    fn path(&self, p: &syn::ExprPath) -> Result<Tokens> {
        let path = &p.path;
        let seg = path.segments.last().unwrap();
        let id = &seg.ident;
        let span = id.span();
        if let Some(x) = path.get_ident()
            && self.vars.contains_key(&x.to_string())
        {
            return Ok(quote_spanned!(span=>::alaya::Expr::from(&#x)));
        }
        let first = path.segments.first().unwrap().ident.to_string();
        let name = if path.segments.len() == 2
            && (matches!(first.as_str(), "List" | "Nat" | "Bool" | "Int")
                || self.custom && first.starts_with(char::is_uppercase))
        {
            Some(format!("{first}.{id}"))
        } else if path.segments.len() == 1 {
            match first.as_str() {
                "exists" => Some("Exists".into()),
                "forall" => Some("Forall".into()),
                "implies" => Some("Imp".into()),
                "True" => Some("True".into()),
                "Nil" | "nil" => Some("List.nil".into()),
                "Cons" | "cons" => Some("List.cons".into()),
                "append" | "map" | "length" | "filter" | "reverse" => Some(format!("List.{id}")),
                _ => None,
            }
        } else {
            None
        };
        let args = self.type_args(&seg.arguments)?;
        if let Some(name) = name {
            if args.is_empty() {
                return Ok(quote_spanned!(span=> ::alaya::constant(#name)));
            }
            return Ok(quote_spanned!(span=> ::alaya::typed(#name,[#(#args),*])));
        }
        if path.is_ident(&self.name) {
            return Err(Error::new_spanned(
                path,
                "recursive definitions need a registered eliminator",
            ));
        }
        let mut item = path.clone();
        item.segments.last_mut().unwrap().arguments = PathArguments::None;
        if !args.is_empty() {
            return Err(Error::new_spanned(
                path,
                "let the declaration infer the type arguments of a user definition",
            ));
        }
        Ok(quote_spanned!(span=>::alaya::defined(#item())))
    }

    pub fn expr(&self, e: &Expr, expected: Hint) -> Result<Tokens> {
        let span = e.span();
        match e {
            Expr::Path(p) if p.qself.is_none() => self.path(p),
            Expr::Paren(p) => self.expr(&p.expr, expected),
            Expr::Group(g) => self.expr(&g.expr, expected),
            Expr::Lit(l) => match &l.lit {
                syn::Lit::Int(n)
                    if n.suffix() == "i64" || (n.suffix().is_empty() && expected == Hint::Int) =>
                {
                    let i = n.base10_parse::<i64>()?;
                    Ok(quote_spanned!(span=>::alaya::int(#i)))
                }
                syn::Lit::Int(n) if n.suffix() == "u64" || n.suffix().is_empty() => {
                    let i = n.base10_parse::<u64>()?;
                    Ok(quote_spanned!(span=>::alaya::nat(#i)))
                }
                syn::Lit::Bool(b) => {
                    let id = if b.value { "Bool.true" } else { "Bool.false" };
                    Ok(quote_spanned!(span=>::alaya::constant(#id)))
                }
                _ => Err(Error::new_spanned(
                    l,
                    "expected an integer or boolean literal",
                )),
            },
            Expr::Unary(u) if matches!(u.op, UnOp::Neg(_)) => {
                if let Expr::Lit(l) = &*u.expr
                    && let syn::Lit::Int(n) = &l.lit
                    && matches!(n.suffix(), "" | "i64")
                {
                    let i = format!("-{}", n.base10_digits())
                        .parse::<i64>()
                        .map_err(|_| Error::new_spanned(l, "integer literal is out of range"))?;
                    return Ok(quote_spanned!(span=>::alaya::int(#i)));
                }
                Err(Error::new_spanned(
                    e,
                    "only negative integer literals are supported",
                ))
            }
            Expr::Call(call) => {
                let mut f = self.expr(&call.func, Hint::Other)?;
                for a in &call.args {
                    let x = self.expr(a, Hint::Other)?;
                    f = quote_spanned!(span=> (#f).at(#x));
                }
                Ok(f)
            }
            Expr::Closure(c)
                if c.inputs.len() == 1
                    && c.asyncness.is_none()
                    && c.capture.is_none()
                    && matches!(c.output, ReturnType::Default) =>
            {
                let Pat::Type(arg) = c.inputs.first().unwrap() else {
                    return Err(Error::new_spanned(
                        &c.inputs,
                        "annotate the bound variable, for example |k: Int|",
                    ));
                };
                let x = variable(&arg.pat)?;
                let dom = self.ty(&arg.ty)?;
                let mut env = self.clone();
                env.insert(&x, hint_ty(&arg.ty));
                let body = env.expr(&c.body, Hint::Other)?;
                Ok(quote_spanned!(span=>::alaya::lambda(#dom,|#x| #body)))
            }
            Expr::Binary(b) => {
                let (l, r) = (self.hint(&b.left), self.hint(&b.right));
                if l != Hint::Other
                    && r != Hint::Other
                    && l != r
                    && !matches!(b.op, BinOp::BitOr(_))
                {
                    return Err(Error::new_spanned(
                        &b.right,
                        format!("cannot combine {l:?} and {r:?}"),
                    ));
                }
                let hint = [l, r, expected]
                    .into_iter()
                    .find(|h| *h != Hint::Other)
                    .unwrap_or_default();
                let int = hint == Hint::Int;
                let (op, flip) = match b.op {
                    BinOp::Eq(_) => ("Eq", false),
                    BinOp::And(_) => ("And", false),
                    BinOp::BitXor(_) => ("List.append", false),
                    BinOp::BitOr(_) => ("List.cons", false),
                    BinOp::Add(_) => (if int { "Int.add" } else { "Nat.add" }, false),
                    BinOp::Mul(_) => (if int { "Int.mul" } else { "Nat.mul" }, false),
                    BinOp::Le(_) | BinOp::Ge(_) => (
                        if int { "Int.le" } else { "Nat.le" },
                        matches!(b.op, BinOp::Ge(_)),
                    ),
                    BinOp::Lt(_) | BinOp::Gt(_) => (
                        if int { "Int.lt" } else { "Nat.lt" },
                        matches!(b.op, BinOp::Gt(_)),
                    ),
                    _ => {
                        return Err(Error::new_spanned(
                            b.op,
                            "unsupported mathematical operator",
                        ));
                    }
                };
                let mut x = self.expr(&b.left, hint)?;
                let mut y = self.expr(&b.right, hint)?;
                if flip {
                    std::mem::swap(&mut x, &mut y);
                }
                Ok(quote_spanned!(span=>::alaya::call(#op,[#x,#y])))
            }
            _ => Err(Error::new_spanned(e, "expected a mathematical expression")),
        }
    }
}
