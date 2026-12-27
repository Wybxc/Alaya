#[alaya::module]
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
                eval(subst(s, e), env) == eval(e, env) by Expr::subst_const();
                _ == n by Expr::eval_const();
                _ == eval(e, mapped) by Expr::eval_const();
            },
            Var(i) => calc! {
                eval(subst(s, e), env) == eval(s(i), env) by Expr::subst_var();
                _ == mapped(i) by variables(i);
                _ == eval(e, mapped) by Expr::eval_var();
            },
            Add(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Add(left, right), env)
                        by Expr::subst_add();
                    _ == eval(left, env) + eval(right, env) by Expr::eval_add();
                    _ == eval(x, mapped) + eval(y, mapped)
                        by eval_with(x, .., variables), eval_with(y, .., variables);
                    _ == eval(e, mapped) by Expr::eval_add();
                }
            }
            Mul(x, y) => {
                let left = subst(s, x);
                let right = subst(s, y);
                calc! {
                    eval(subst(s, e), env) == eval(Mul(left, right), env)
                        by Expr::subst_mul();
                    _ == eval(left, env) * eval(right, env) by Expr::eval_mul();
                    _ == eval(x, mapped) * eval(y, mapped)
                        by eval_with(x, .., variables), eval_with(y, .., variables);
                    _ == eval(e, mapped) by Expr::eval_mul();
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
