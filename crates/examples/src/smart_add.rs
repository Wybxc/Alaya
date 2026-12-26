#[svr_proof::module]
pub mod addition {
    pub fn value_sum(
        left: Expr,
        right: Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(smartAdd(left, right), env) == eval(left, env) + eval(right, env)) {
        #[given(literal, other)]
        if right == Const(0) {
            let vanished: proof!(eval(right, env) == 0) = calc! {
                eval(right, env) == eval(Const(0), env) => Eq::lift(literal);
                _ == 0 => Expr::eval_const();
            };
            calc! {
                eval(smartAdd(left, right), env) == eval(smartAdd(left, Const(0)), env)
                    => Eq::lift(literal);
                _ == eval(left, env) => Eq::lift(Expr::drop_zero());
                _ == eval(left, env) + 0 => Eq::symm(Int::add_zero());
                _ == eval(left, env) + eval(right, env) => Eq::lift(Eq::symm(vanished));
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
