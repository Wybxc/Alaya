#[svr_proof::module]
pub mod induction {
    #[decreases(e)]
    pub fn eval_subst(
        e: Expr,
        s: fn(Nat) -> Expr,
        env: fn(Nat) -> Int,
    ) -> proof!(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env))) {
        match e {
            Const(_) | Var(_) => auto(),
            Add(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                let mapped = |i: Nat| eval(s(i), env);
                calc! {
                    eval(subst(s, e), env) == eval(subst(s, x), env) + eval(subst(s, y), env) => auto();
                    _ == eval(x, mapped) + eval(y, mapped)
                        => Eq::congr(Eq::congr(Eq::refl(Int::add), left), right);
                    _ == eval(e, mapped) => auto();
                }
            }
            Mul(x, y) => {
                let left = eval_subst(x, s, env);
                let right = eval_subst(y, s, env);
                let mapped = |i: Nat| eval(s(i), env);
                calc! {
                    eval(subst(s, e), env) == eval(subst(s, x), env) * eval(subst(s, y), env) => auto();
                    _ == eval(x, mapped) * eval(y, mapped)
                        => Eq::congr(Eq::congr(Eq::refl(Int::mul), left), right);
                    _ == eval(e, mapped) => auto();
                }
            }
        }
    }
}
