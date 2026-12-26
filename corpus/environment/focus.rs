#[svr_proof::module]
pub mod induction {
    #[decreases(e)]
    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        let mapped = |i: Nat| eval(s(i), env);
        match e {
            Const(_) => auto(),
            Var(i) => {
                calc! {
                    eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var(s, i));
                    _ == mapped(i) => Eq::beta();
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_var(i, mapped));
                }
            }
            Add(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(subst(s, x), env) + eval(subst(s, y), env)
                        => auto();
                    _ == eval(x, mapped) + eval(y, mapped) => Eq::lift(left, right);
                    _ == eval(e, mapped) => auto();
                }
            }
            Mul(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(subst(s, x), env) * eval(subst(s, y), env)
                        => auto();
                    _ == eval(x, mapped) * eval(y, mapped) => Eq::lift(left, right);
                    _ == eval(e, mapped) => auto();
                }
            }
        }
    }
}
