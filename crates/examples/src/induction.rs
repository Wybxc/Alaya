#[svr_proof::module]
pub mod induction {
    #[decreases(xs)]
    pub fn filter_length_le<A>(
        keep: fn(A) -> Bool,
        xs: List<A>,
    ) -> proof!(length(filter(keep, xs)) <= length(xs)) {
        match xs {
            Nil => transport(
                Eq::congr(
                    Eq::congr(
                        Eq::refl(Nat::le),
                        Eq::congr(Eq::refl(length::<A>), List::filter_nil(keep)),
                    ),
                    Eq::refl(length(xs)),
                ),
                Nat::le_refl(length(xs)),
            ),
            Cons(x, tail) => {
                let ih = filter_length_le(keep, tail);
                let rest = filter(keep, tail);
                let yes = cons(x, rest);
                let split = List::filter_cons(keep, x, tail);
                let total = List::length_cons(x, tail);

                match keep(x) {
                    #[given(included)]
                    true => {
                        let size = calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::congr(Eq::refl(length::<A>), split);
                            _ == length(Bool::cases(yes, rest, true))
                                => Eq::congr(Eq::refl(length::<A>), Eq::congr(Eq::refl(Bool::cases(yes, rest)), included));
                            _ == length(yes) => Eq::congr(Eq::refl(length::<A>), Bool::cases_true(yes, rest));
                            _ == succ(length(rest)) => List::length_cons(x, rest);
                        };
                        transport(
                            Eq::congr(Eq::congr(Eq::refl(Nat::le), size), total),
                            Nat::succ_le_succ(ih),
                        )
                    }
                    #[given(excluded)]
                    false => {
                        let size = calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::congr(Eq::refl(length::<A>), split);
                            _ == length(Bool::cases(yes, rest, false))
                                => Eq::congr(Eq::refl(length::<A>), Eq::congr(Eq::refl(Bool::cases(yes, rest)), excluded));
                            _ == length(rest) => Eq::congr(Eq::refl(length::<A>), Bool::cases_false(yes, rest));
                        };
                        transport(
                            Eq::congr(Eq::congr(Eq::refl(Nat::le), size), total),
                            Nat::le_step(ih),
                        )
                    }
                }
            }
        }
    }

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
