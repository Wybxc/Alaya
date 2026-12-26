#[svr_proof::module]
pub mod induction {
    #[decreases(e)]
    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        match e {
            Const(_) => auto(),
            Var(i) => {
                let mapped = |j: Nat| eval(s(j), env);
                calc! {
                    eval(subst(s, e), env) == eval(s(i), env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_var(s, i)), Eq::refl(env));
                    _ == eval(e, mapped) => Eq::symm(normalize(Expr::eval_var(i, mapped), 128));
                }
            }
            Add(x, y) | Mul(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                auto()
            }
        }
    }
}
