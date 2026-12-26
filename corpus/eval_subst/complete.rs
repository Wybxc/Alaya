#[svr_proof::module]
pub mod induction {
    #[decreases(e)]
    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        match e {
            Const(n) => {
                let mapped = |i: Nat| eval(s(i), env);
                calc! {
                    eval(subst(s, e), env) == eval(e, env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_const(s, n)), Eq::refl(env));
                    _ == n => Expr::eval_const(n, env);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_const(n, mapped));
                }
            }
            Var(i) => {
                let mapped = |j: Nat| eval(s(j), env);
                calc! {
                    eval(subst(s, e), env) == eval(s(i), env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_var(s, i)), Eq::refl(env));
                    _ == eval(e, mapped) => Eq::symm(normalize(Expr::eval_var(i, mapped), 128));
                }
            }
            Add(x, y) => {
                let mapped = |i: Nat| eval(s(i), env);
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(Expr::add(subst(s, x), subst(s, y)), env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_add(s, x, y)), Eq::refl(env));
                    _ == eval(subst(s, x), env) + eval(subst(s, y), env)
                        => Expr::eval_add(subst(s, x), subst(s, y), env);
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::congr(Eq::congr(Eq::refl(Int::add), left), right);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_add(x, y, mapped));
                }
            }
            Mul(x, y) => {
                let mapped = |i: Nat| eval(s(i), env);
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                calc! {
                    eval(subst(s, e), env) == eval(Expr::mul(subst(s, x), subst(s, y)), env)
                        => Eq::congr(Eq::congr(Eq::refl(Expr::eval), Expr::subst_mul(s, x, y)), Eq::refl(env));
                    _ == eval(subst(s, x), env) * eval(subst(s, y), env)
                        => Expr::eval_mul(subst(s, x), subst(s, y), env);
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::congr(Eq::congr(Eq::refl(Int::mul), left), right);
                    _ == eval(e, mapped) => Eq::symm(Expr::eval_mul(x, y, mapped));
                }
            }
        }
    }
}
