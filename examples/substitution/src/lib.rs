#![forbid(unsafe_code)]

use expressions::simplifier::Expr;

pub fn substitute(e: Expr, slot: usize, value: &Expr) -> Expr {
    use Expr::*;
    match e {
        Var(i) if i == slot => value.clone(),
        Const(_) | Var(_) => e,
        Add(x, y) => Add(
            Box::new(substitute(*x, slot, value)),
            Box::new(substitute(*y, slot, value)),
        ),
        Mul(x, y) => Mul(
            Box::new(substitute(*x, slot, value)),
            Box::new(substitute(*y, slot, value)),
        ),
    }
}
