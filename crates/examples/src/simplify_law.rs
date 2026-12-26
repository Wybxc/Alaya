#[svr_proof::module]
pub mod simplification {
    #[decreases(e)]
    pub fn eval_simplify(
        e: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(simplify(e), env) == eval(e, env)) {
        match e {
            Const(_) => Eq::lift(Expr::simplify_const()),
            Var(_) => Eq::lift(Expr::simplify_var()),
            Add(x, y) => {
                // smartAdd drops the right child when its simplified form is Const(0).
                let left = simplify(x);
                let right = simplify(y);
                calc! {
                    eval(simplify(e), env) == eval(Expr::smartAdd(left, right), env)
                        => Eq::lift(Expr::simplify_add());
                    _ == eval(left, env) + eval(right, env)
                        => Expr::eval_smartAdd();
                    _ == eval(x, env) + eval(y, env)
                        => Eq::lift(eval_simplify(x, env), eval_simplify(y, env));
                    _ == eval(e, env) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = simplify(x);
                let right = simplify(y);
                calc! {
                    eval(simplify(e), env) == eval(Expr::mul(left, right), env)
                        => Eq::lift(Expr::simplify_mul());
                    _ == eval(left, env) * eval(right, env)
                        => Expr::eval_mul();
                    _ == eval(x, env) * eval(y, env)
                        => Eq::lift(eval_simplify(x, env), eval_simplify(y, env));
                    _ == eval(e, env) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }
}
