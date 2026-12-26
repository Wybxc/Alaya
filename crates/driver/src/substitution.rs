//! A read-only replacement and a moved input. Recursive calls must
//! preserve both the index and shared reference, in argument order.
use crate::owned::{place, spelling};
use serde_json::{Value as Json, json};
use syn::{Expr, Item, Stmt};

type Result<T> = std::result::Result<T, String>;

fn leaf(e: &Expr) -> Result<Json> {
    match spelling(e).as_str() {
        "e" => Ok(json!("input")),
        "value.clone()" => Ok(json!("copy")),
        other => Err(format!("unsupported leaf expression {other}")),
    }
}

fn call(e: &Expr) -> Result<Json> {
    if let Expr::Call(boxed) = e
        && spelling(&boxed.func) == "Box::new"
        && boxed.args.len() == 1
        && let Expr::Call(f) = &boxed.args[0]
        && spelling(&f.func) == "substitute"
        && f.args.len() == 3
        && spelling(&f.args[1]) == "slot"
        && spelling(&f.args[2]) == "value"
    {
        return place(&f.args[0]);
    }
    Err(format!(
        "expected a boxed recursive call, got {}",
        spelling(e)
    ))
}

fn node(e: &Expr) -> Result<Json> {
    if let Expr::Call(c) = e
        && c.args.len() == 2
    {
        let op = match spelling(&c.func).as_str() {
            "Add" => "add",
            "Mul" => "mul",
            _ => return Err("unknown node".into()),
        };
        return Ok(json!({"op": op, "left": call(&c.args[0])?, "right": call(&c.args[1])?}));
    }
    Err("expected a binary node".into())
}

pub fn lower(src: &str) -> Result<Json> {
    let file = syn::parse_file(src).map_err(|e| e.to_string())?;
    let [Item::Use(tree), Item::Fn(f)] = file.items.as_slice() else {
        return Err("expected an import and one function".into());
    };
    if spelling(tree) != "usesvr_runtime::simplifier::Expr;"
        || spelling(&f.sig) != "fnsubstitute(e:Expr,slot:usize,value:&Expr)->Expr"
    {
        return Err("wrong substitution entry".into());
    }
    let [
        Stmt::Item(Item::Use(import)),
        Stmt::Expr(Expr::Match(m), None),
    ] = f.block.stmts.as_slice()
    else {
        return Err("expected an outer match".into());
    };
    let [test, other, add, mul] = m.arms.as_slice() else {
        return Err("expected a guard and three arms".into());
    };
    if spelling(import) != "useExpr::*;"
        || spelling(&m.expr) != "e"
        || spelling(&test.pat) != "Var(i)"
        || spelling(&other.pat) != "Const(_)|Var(_)"
        || spelling(&add.pat) != "Add(x,y)"
        || spelling(&mul.pat) != "Mul(x,y)"
        || m.arms[1..].iter().any(|a| a.guard.is_some())
    {
        return Err("unsupported match pattern".into());
    }
    let comparison = match test.guard.as_ref().map(|(_, g)| spelling(g)).as_deref() {
        Some("i==slot") => "eq",
        Some("i!=slot") => "ne",
        _ => return Err("expected an index comparison".into()),
    };
    Ok(
        json!({"test":comparison, "hit":leaf(&test.body)?, "miss":leaf(&other.body)?,
              "add":node(&add.body)?, "mul":node(&mul.body)?}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    const SRC: &str = include_str!("../../transform/src/lib.rs");

    #[test]
    fn preserves_guard_clone_operands_and_constructor() {
        let ast = lower(SRC).unwrap();
        for (from, to) in [
            ("i == slot", "i != slot"),
            ("value.clone()", "e"),
            ("*x,", "*y,"),
            ("=> Add(", "=> Mul("),
        ] {
            assert_ne!(lower(&SRC.replace(from, to)).unwrap(), ast);
        }
        for from in ["*y, slot, value", "*x, slot, value"] {
            assert!(lower(&SRC.replace(from, "*x, 0, value")).is_err());
        }
    }
}
