//! Receives goals from the verifier and writes only evidence.
mod compose;

use alaya::{Catalog, Claim, Term, Ty};
use expression_search::{certify, eval};
use expressions::simplifier::{Expr, simplify};
use serde_json::{Value, json};
use std::{env, error::Error, fs, path::Path};

fn natural(term: &Term) -> Option<u64> {
    if *term == Term::nat(0) {
        return Some(0);
    }
    if let Term::App(f, n) = term
        && **f == Term::symbol("Nat.succ")
    {
        return natural(n)?.checked_add(1);
    }
    let ([], x, y) = term.binary_args("Nat.mul").ok()? else {
        return None;
    };
    natural(x)?.checked_mul(natural(y)?)
}

fn reify(term: &Term) -> Option<Expr> {
    arithmetic(term, None)
}

fn arithmetic(term: &Term, binder: Option<usize>) -> Option<Expr> {
    if let Some(slot) = binder
        && *term == Term::Var(0)
    {
        return Some(Expr::Var(slot));
    }
    if let Term::App(f, n) = term {
        if **f == Term::Var(usize::from(binder.is_some())) {
            let i = usize::try_from(natural(n)?).ok()?;
            return (Some(i) != binder).then_some(Expr::Var(i));
        }
        if **f == Term::symbol("Int.ofNat") {
            return Some(Expr::Const(natural(n)?.try_into().ok()?));
        }
        if **f == Term::symbol("Int.negSucc") {
            return Some(Expr::Const(-1 - i64::try_from(natural(n)?).ok()?));
        }
    }
    if let Ok(([], a, b)) = term.binary_args("Int.add") {
        return Some(Expr::Add(
            arithmetic(a, binder)?.into(),
            arithmetic(b, binder)?.into(),
        ));
    }
    let ([], a, b) = term.binary_args("Int.mul").ok()? else {
        return None;
    };
    Some(Expr::Mul(
        arithmetic(a, binder)?.into(),
        arithmetic(b, binder)?.into(),
    ))
}

fn tree(e: &Expr) -> Value {
    match e {
        Expr::Const(n) => json!(["c", n]),
        Expr::Var(n) => json!(["v", n]),
        Expr::Add(l, r) => json!(["+", tree(l), tree(r)]),
        Expr::Mul(l, r) => json!(["*", tree(l), tree(r)]),
    }
}

fn depth(e: &Expr) -> usize {
    match e {
        Expr::Const(_) | Expr::Var(_) => 1,
        Expr::Add(l, r) | Expr::Mul(l, r) => 1 + depth(l).max(depth(r)),
    }
}

fn produce(db: &Catalog, file: &Path, dir: &Path) -> Result<(), Box<dyn Error>> {
    let claim = Claim::decode(&fs::read_to_string(file)?)?;
    let (domain, body) = claim.target.bind("Forall")?;
    let (ty, lhs, rhs) = body.equation()?;
    if *domain != Ty::nat().arrow(Ty::int()) || *ty != Ty::int() {
        return Err("expected an integer equality under Nat → Int".into());
    }
    let name = file
        .file_name()
        .and_then(|s| s.to_str())
        .and_then(|s| s.strip_suffix(".claim.json"))
        .ok_or("expected NAME.claim.json")?;
    if let Term::App(f, value) = lhs
        && let Term::Lam(ty, inner) = f.as_ref()
    {
        if *ty != Ty::int() {
            return Err("only a local integer may be inlined".into());
        }
        let receipt = compose::produce(inner, value, rhs)?;
        fs::write(
            dir.join(format!("{name}.compose.json")),
            serde_json::to_vec(&receipt)?,
        )?;
        return Ok(());
    }
    let input = reify(lhs).ok_or("unsupported arithmetic")?;
    let output = simplify(input.clone());
    if *lhs != eval(&input, &Term::Var(0)) || *rhs != eval(&output, &Term::Var(0)) {
        return Err("the implementation did not close this goal".into());
    }
    let receipt = json!([
        "svr/run/1",
        "svr.runtime.simplify.correct/v1",
        tree(&input),
        tree(&output),
        depth(&input)
    ]);
    fs::write(
        dir.join(format!("{name}.run.json")),
        serde_json::to_vec(&receipt)?,
    )?;
    let proof = certify(db, &claim)?;
    fs::write(
        dir.join(format!("{name}.rewrite.json")),
        serde_json::to_vec(&proof)?,
    )?;
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = env::args_os().skip(1);
    let dir = args.next().ok_or("expression-search DIR CLAIM...")?;
    let dir = Path::new(&dir);
    fs::create_dir_all(dir)?;
    let db = Catalog::standard();
    let mut files = args.peekable();
    files.peek().ok_or("no claims")?;
    for file in files {
        produce(&db, Path::new(&file), dir)?;
    }
    Ok(())
}

#[test]
fn reification_respects_machine_boundaries() {
    let roundtrip = |e: Expr| assert_eq!(reify(&eval(&e, &Term::Var(0))), Some(e));
    for c in [i64::MIN, -1, 0, 7, i64::MAX] {
        roundtrip(Expr::Const(c));
    }
    roundtrip(Expr::Var(usize::MAX));
    assert!(reify(&Term::symbol("Int.ofNat").app(Term::nat(u64::MAX))).is_none());
}
