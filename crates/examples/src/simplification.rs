#[svr_proof::module]
pub mod simplification {
    #[theorem]
    #[decreases(e)]
    #[ensures(eval(simplify(e), env) == eval(e, env))]
    pub fn eval_simplify(e: Expr, env: fn(Nat) -> Int) {
        match e {
            Const(_) | Var(_) => {}
            Add(x, y) => {
                eval_simplify(x, env);
                eval_simplify(y, env);
                Expr::eval_smartAdd(simplify(x), simplify(y), env);
            }
            Mul(x, y) => {
                eval_simplify(x, env);
                eval_simplify(y, env);
            }
        }
    }
}
