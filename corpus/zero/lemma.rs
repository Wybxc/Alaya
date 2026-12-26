#[svr_proof::module]
pub mod addition {
    pub fn value_sum(
        left: Expr,
        right: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(smartAdd(left, right), env) == eval(left, env) + eval(right, env)) {
        fn value_of_zero(e: Expr, h: proof!(e == Const(0))) -> proof!(eval(e, env) == 0) {
            calc! {
                eval(e, env) == eval(Const(0), env) => Eq::lift(h);
                _ == 0 => Expr::eval_const();
            }
        }
        #[given(literal, other)]
        if right == Const(0) {
            calc! {
                eval(smartAdd(left, right), env) == eval(smartAdd(left, Const(0)), env)
                    => Eq::lift(literal);
                _ == eval(left, env) => Eq::lift(Expr::drop_zero());
                _ == eval(left, env) + 0 => Eq::symm(Int::add_zero());
                _ == eval(left, env) + eval(right, env)
                    => Eq::lift(Eq::symm(value_of_zero(literal)));
            }
        } else {
            calc! {
                eval(smartAdd(left, right), env) == eval(Add(left, right), env)
                    => Eq::lift(Expr::keep_add(other));
                _ == eval(left, env) + eval(right, env) => Expr::eval_add();
            }
        }
    }
}
