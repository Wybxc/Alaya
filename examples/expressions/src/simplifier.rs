// Adapted from Alaya validation/producers/strategies/src/simplifier.rs, Apache-2.0. See LICENSE.
// The runtime module is compiled without the proof producer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Const(i64),
    Var(usize),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
}

pub fn simplify(e: Expr) -> Expr {
    use Expr::*;
    match e {
        Const(_) | Var(_) => e,
        Add(x, y) => {
            let x = simplify(*x);
            match simplify(*y) {
                Const(0) => x,
                y => Add(Box::new(x), Box::new(y)),
            }
        }
        Mul(x, y) => Mul(Box::new(simplify(*x)), Box::new(simplify(*y))),
    }
}
