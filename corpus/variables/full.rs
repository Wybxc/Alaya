#[svr_proof::module]
pub mod substitution {
    #[decreases(e)]
    fn eval_with(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
        mapped: fn(Nat) -> Int,
        variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i)),
    ) -> proof!(eval(subst(s, e), env) == eval(e, mapped)) {
        match e {
            Const(n) => calc! {
                eval(subst(s, e), env) == eval(e, env) => Eq::lift(Expr::subst_const());
                _ == n => Expr::eval_const();
                _ == eval(e, mapped) => Eq::symm(Expr::eval_const());
            },
            Var(i) => calc! {
                eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var());
                _ == mapped(i) => variables(i);
                _ == eval(e, mapped) => Eq::symm(Expr::eval_var());
            },
            Add(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Add(left, right), env)
                        => Eq::lift(Expr::subst_add());
                    _ == eval(left, env) + eval(right, env) => Expr::eval_add();
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::lift(
                            eval_with(x, s, env, mapped, variables),
                            eval_with(y, s, env, mapped, variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_add());
                }
            }
            Mul(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Mul(left, right), env)
                        => Eq::lift(Expr::subst_mul());
                    _ == eval(left, env) * eval(right, env) => Expr::eval_mul();
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::lift(
                            eval_with(x, s, env, mapped, variables),
                            eval_with(y, s, env, mapped, variables),
                        );
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_mul());
                }
            }
        }
    }

    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        eval_with(e, s, env, mapped, |i| Eq::beta())
    }
}
