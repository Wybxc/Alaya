//! Extraction is untrusted. The Lean renderer consumes exactly this syntax,
//! including the order of moves, recursive arguments and arm results.
use quote::ToTokens;
use serde_json::{Value as Json, json};
use syn::{Expr, Item, Pat, Stmt, UnOp};

type Result<T> = std::result::Result<T, String>;

pub(super) fn spelling(t: &impl ToTokens) -> String {
    t.to_token_stream().to_string().replace(' ', "")
}

fn name(t: &impl ToTokens) -> Result<&'static str> {
    match spelling(t).as_str() {
        "x" => Ok("lhs"),
        "y" => Ok("rhs"),
        "e" => Ok("arg"),
        other => Err(format!("unsupported local {other}")),
    }
}

pub(super) fn place(e: &Expr) -> Result<Json> {
    match e {
        Expr::Path(_) => Ok(json!({"local": {"x": name(e)?}})),
        Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => {
            Ok(json!({"unbox": {"x": name(&u.expr)?}}))
        }
        _ => Err(format!("expected a live place, got {}", spelling(e))),
    }
}

fn value(e: &Expr) -> Result<Json> {
    match e {
        Expr::Call(c) if spelling(&c.func) == "simplify" && c.args.len() == 1 => {
            Ok(json!({"call": {"p": place(&c.args[0])?}}))
        }
        _ if spelling(e) == "Const(0)" => Ok(json!("zero")),
        _ => Ok(json!({"move": {"p": place(e)?}})),
    }
}

fn boxed(e: &Expr) -> Result<Json> {
    if let Expr::Call(c) = e
        && spelling(&c.func) == "Box::new"
        && c.args.len() == 1
    {
        return value(&c.args[0]);
    }
    Err(format!("expected Box::new, got {}", spelling(e)))
}

fn block(stmts: &[Stmt]) -> Result<Json> {
    match stmts {
        [Stmt::Local(binding), rest @ ..] => {
            let Some(init) = &binding.init else {
                return Err("uninitialized binding".into());
            };
            if init.diverge.is_some() {
                return Err("let-else is outside the fragment".into());
            }
            Ok(
                json!({"bind": {"name": name(&binding.pat)?, "rhs": value(&init.expr)?,
                                 "rest": block(rest)?}}),
            )
        }
        [Stmt::Expr(e, None)] => body(e),
        _ => Err("expected bindings followed by a result".into()),
    }
}

fn body(e: &Expr) -> Result<Json> {
    match e {
        Expr::Block(b) => block(&b.block.stmts),
        Expr::Call(c) if c.args.len() == 2 => {
            let op = match spelling(&c.func).as_str() {
                "Add" => "add",
                "Mul" => "mul",
                _ => return Err("unknown constructor".into()),
            };
            Ok(json!({"node": {"op": op, "left": boxed(&c.args[0])?, "right": boxed(&c.args[1])?}}))
        }
        Expr::Match(m) => {
            let [zero, other] = m.arms.as_slice() else {
                return Err("expected a zero match with two branches".into());
            };
            if zero.guard.is_some()
                || other.guard.is_some()
                || spelling(&zero.pat) != "Const(0)"
                || !matches!(other.pat, Pat::Ident(_))
            {
                return Err("expected Const(0) and an unguarded binding".into());
            }
            Ok(
                json!({"matchZero": {"v": value(&m.expr)?, "yes": body(&zero.body)?,
                  "name": name(&other.pat)?, "other": body(&other.body)?}}),
            )
        }
        _ => Ok(json!({"ret": {"v": value(e)?}})),
    }
}

pub fn lower(src: &str) -> Result<Json> {
    let module = syn::parse_file(src).map_err(|e| e.to_string())?;
    let [Item::Enum(tree), Item::Fn(f)] = module.items.as_slice() else {
        return Err("expected an enum and a single simplifier".into());
    };
    if tree.ident != "Expr" || spelling(&f.sig) != "fnsimplify(e:Expr)->Expr" {
        return Err("unexpected type or signature".into());
    }
    let [
        Stmt::Item(Item::Use(import)),
        Stmt::Expr(Expr::Match(m), None),
    ] = f.block.stmts.as_slice()
    else {
        return Err("expected a top-level match".into());
    };
    let [atom, add, mul] = m.arms.as_slice() else {
        return Err("incomplete or overlapping expression arms".into());
    };
    if spelling(import) != "useExpr::*;"
        || spelling(&m.expr) != "e"
        || m.arms.iter().any(|a| a.guard.is_some())
        || spelling(&atom.pat) != "Const(_)|Var(_)"
        || spelling(&add.pat) != "Add(x,y)"
        || spelling(&mul.pat) != "Mul(x,y)"
    {
        return Err("expected the four Expr constructors in canonical order".into());
    }
    Ok(json!({"atom": body(&atom.body)?, "add": body(&add.body)?, "mul": body(&mul.body)?}))
}

#[cfg(test)]
mod tests {
    use super::*;
    const SRC: &str = include_str!("../../runtime/src/simplifier.rs");

    #[test]
    fn syntax_changes_are_observable() {
        let ast = lower(SRC).unwrap();
        for (from, to) in [
            ("Const(0) => x", "Const(0) => Const(0)"),
            ("simplify(*x)", "simplify(*y)"),
            ("y => Add(", "y => Mul("),
        ] {
            assert_ne!(ast, lower(&SRC.replace(from, to)).unwrap());
        }
        for (from, to) in [
            ("Const(0) =>", "Const(0) if true =>"),
            ("simplify(*y)", "foreign(*y)"),
            ("let x =", "panic!(); let x ="),
        ] {
            assert!(lower(&SRC.replace(from, to)).is_err());
        }
    }
}
