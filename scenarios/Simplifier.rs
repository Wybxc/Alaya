enum Expr {
    Const(i64), Var(usize), Add(Box<Expr>, Box<Expr>), Mul(Box<Expr>, Box<Expr>),
}

#[logic]
fn eval(e: Expr, env: Map<usize, Int>) -> Int {
    match e {
        Expr::Const(n) => n as Int,
        Expr::Var(i) => env[i],
        Expr::Add(x, y) => eval(*x, env) + eval(*y, env),
        Expr::Mul(x, y) => eval(*x, env) * eval(*y, env),
    }
}

#[logic]
fn equivalent(x: Expr, y: Expr) -> Prop {
    forall(|env: Map<usize, Int>| eval(x, env) == eval(y, env))
}

#[ensures(equivalent(old(e), result))]
fn simplify(e: Expr) -> Expr {
    use Expr::*;
    match e {
        Add(x, y) => match simplify(*y) {
            Const(0) => simplify(*x),
            r => Add(Box::new(simplify(*x)), Box::new(r)),
        },
        Mul(x, y) => Mul(Box::new(simplify(*x)), Box::new(simplify(*y))),
        e => e,
    }
}
