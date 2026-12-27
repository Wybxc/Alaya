#[alaya::module]
pub mod addition {
    pub fn value_sum(
        left: Expr,
        right: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(smartAdd(left, right), env) == eval(left, env) + eval(right, env)) {
        #[given(literal, other)]
        if right == Const(0) {
            let vanished: proof!(eval(right, env) == 0) = calc! {
                eval(right, env) == eval(Const(0), env) by literal;
                _ == 0 by Expr::eval_const();
            };
            calc! {
                eval(smartAdd(left, right), env) == eval(smartAdd(left, Const(0)), env)
                    by literal;
                _ == eval(left, env) by Expr::drop_zero();
                _ == eval(left, env) + 0 by Int::add_zero();
                _ == eval(left, env) + eval(right, env) by vanished;
            }
        } else {
            calc! {
                eval(smartAdd(left, right), env) == eval(Add(left, right), env)
                    by Expr::keep_add(other);
                _ == eval(left, env) + eval(right, env) by Expr::eval_add();
            }
        }
    }
}
