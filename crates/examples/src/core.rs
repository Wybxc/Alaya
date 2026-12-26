#[svr_proof::module]
pub mod fundamentals {
    #[theorem]
    #[decreases(xs)]
    #[ensures(reverse(append(xs, ys)) == append(reverse(ys), reverse(xs)))]
    fn reverse_append<A>(xs: List<A>, ys: List<A>) {
        match xs {
            Nil => {}
            Cons(x, tail) => {
                reverse_append(tail, ys);
                List::append_assoc(reverse(ys), reverse(tail), cons(x, nil()));
            }
        }
    }

    #[theorem]
    #[decreases(xs)]
    #[ensures(reverse(reverse(xs)) == xs)]
    pub fn reverse_reverse<A>(xs: List<A>) {
        match xs {
            Nil => {}
            Cons(x, tail) => {
                reverse_append(reverse(tail), cons(x, nil()));
                reverse_reverse(tail);
            }
        }
    }

    #[theorem]
    #[decreases(xs)]
    #[ensures(length(filter(keep, xs)) <= length(xs))]
    pub fn filter_length_le<A>(keep: fn(A) -> Bool, xs: List<A>) {
        match xs {
            Nil => {}
            Cons(x, tail) => {
                filter_length_le(keep, tail);
                let kept = length(filter(keep, tail));
                let total = length(tail);
                match keep(x) {
                    true => Nat::succ_le_succ(kept, total),
                    false => Nat::le_step(kept, total),
                }
            }
        }
    }

    #[theorem]
    #[decreases(e)]
    #[ensures(eval(subst(s, e), env) == eval(e, |i| eval(s(i), env)))]
    pub fn eval_subst(e: Expr, s: fn(Nat) -> Expr, env: fn(Nat) -> Int) {
        match e {
            Const(_) | Var(_) => {}
            Add(x, y) | Mul(x, y) => {
                eval_subst(x, s, env);
                eval_subst(y, s, env);
            }
        }
    }

    #[theorem]
    #[ensures(n <= result)]
    pub fn two_steps(n: Int) -> Int {
        #[theorem]
        #[ensures(start < result)]
        fn greater(start: Int) -> Int {
            #[using(Int::lt_add_one)]
            return start + 1;
        }

        let a = greater(n);
        let b = greater(a);
        let first = Int::le_of_lt(n, a);
        let second = Int::le_of_lt(a, b);
        #[using(first, second)]
        let bound = Int::le_trans(n, a, b);
        #[using(bound)]
        return b;
    }
}
