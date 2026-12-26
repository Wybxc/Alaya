#[svr_proof::module]
pub mod lambda {
    #[theorem]
    #[decreases(term)]
    #[requires(typed(src, term, ty))]
    #[requires(env(src, dst, sigma))]
    #[ensures(typed(dst, sub(sigma, term), ty))]
    pub fn substitution(term: Tm, src: List<Tp>, dst: List<Tp>, sigma: fn(Nat) -> Tm, ty: Tp) {
        match term {
            Var(i) => {
                Typing::var_inv(src, i, ty);
                Typing::image(src, dst, sigma, i, ty);
            }
            Abs(a, body) => {
                let b = Typing::abs_inv(src, a, body, ty);
                Typing::lift(src, dst, sigma, a);
                substitution(body, cons(a, src), cons(a, dst), up(sigma), b);
                Typing::abstract_term(dst, a, sub(up(sigma), body), b);
            }
            App(f, x) => {
                let a = Typing::app_inv(src, f, x, ty);
                substitution(f, src, dst, sigma, arr(a, ty));
                substitution(x, src, dst, sigma, a);
                Typing::apply_term(dst, sub(sigma, f), sub(sigma, x), a, ty);
            }
        }
    }

    #[theorem]
    #[decreases(term)]
    #[requires(typed(ctx, term, ty))]
    #[requires(step(term, out))]
    #[ensures(typed(ctx, out, ty))]
    pub fn preservation(term: Tm, out: Tm, ctx: List<Tp>, ty: Tp) {
        match term {
            Var(i) => {
                Step::no_var(i, out);
                False::elim(typed(ctx, out, ty));
            }
            Abs(a, body) => {
                let b = Typing::abs_inv(ctx, a, body, ty);
                let reduced = Step::body(a, body, out);
                preservation(body, reduced, cons(a, ctx), b);
                Typing::abstract_term(ctx, a, reduced, b);
            }
            App(f, x) => {
                let domain = Typing::app_inv(ctx, f, x, ty);
                match Step::application(f, x, out) {
                    Beta(a, body) => {
                        Typing::cast_term(ctx, f, abs(a, body), arr(domain, ty));
                        Typing::arrow_inv(ctx, a, body, domain, ty);
                        Typing::cast_type(ctx, x, domain, a);
                        Typing::singleton(ctx, x, a);
                        substitution(body, cons(a, ctx), ctx, single(x), ty);
                    }
                    Function(g) => {
                        preservation(f, g, ctx, arr(domain, ty));
                        Typing::apply_term(ctx, g, x, domain, ty);
                    }
                    Argument(y) => {
                        preservation(x, y, ctx, domain);
                        Typing::apply_term(ctx, f, y, domain, ty);
                    }
                }
            }
        }
    }
}
