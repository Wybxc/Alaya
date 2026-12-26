#[svr_proof::module]
pub mod lambda {
    #[decreases(term)]
    pub fn substitution(
        term: Tm,
        src: List<Tp>,
        dst: List<Tp>,
        sigma: fn(Nat) -> Tm,
        ty: Tp,
        ht: proof!(typed(src, term, ty)),
        hs: proof!(env(src, dst, sigma)),
    ) -> proof!(typed(dst, sub(sigma, term), ty)) {
        match term {
            Var(i) => {
                let image = Typing::image(hs, Typing::var_inv(ht));
                Typing::cast_term(image, Eq::symm(Tm::sub_var(sigma, i)))
            }
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let lifted: proof!(env(cons(a, src), cons(a, dst), up(sigma))) = Typing::lift(hs);
                let under: proof!(typed(cons(a, dst), sub(up(sigma), body), b)) =
                    substitution(hbody, lifted);
                let lam = Typing::abstract_term(under);
                let original = Typing::cast_type(lam, Eq::symm(arrow));
                Typing::cast_term(original, Eq::symm(Tm::sub_abs(sigma, a, body)))
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                let left: proof!(typed(dst, sub(sigma, f), arr(domain, ty))) = substitution(hf, hs);
                let right: proof!(typed(dst, sub(sigma, x), domain)) = substitution(hx, hs);
                let app = Typing::apply_term(left, right);
                Typing::cast_term(app, Eq::symm(Tm::sub_app(sigma, f, x)))
            }
        }
    }

    #[decreases(term)]
    pub fn preservation(
        term: Tm,
        out: Tm,
        ctx: List<Tp>,
        ty: Tp,
        ht: proof!(typed(ctx, term, ty)),
        reduces: proof!(step(term, out)),
    ) -> proof!(typed(ctx, out, ty)) {
        match term {
            Var(i) => False::elim(Step::no_var(i, out, reduces)),
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ctx, a, body, ty, ht);
                let (next, (inner, shape)) = Step::body(a, body, out, reduces);
                let ih = preservation(body, next, cons(a, ctx), b, hbody, inner);
                let lam = Typing::abstract_term(ih);
                let original = Typing::cast_type(lam, Eq::symm(arrow));
                Typing::cast_term(original, Eq::symm(shape))
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ctx, f, x, ty, ht);
                match Step::application(f, x, out, reduces) {
                    Beta(a, body, (redex, shape)) => {
                        let function = Typing::cast_term(hf, redex);
                        let (domain_eq, hbody) = Typing::arrow_inv(function);
                        let argument = Typing::cast_type(hx, domain_eq);
                        let image = Typing::singleton(argument);
                        let beta =
                            substitution(body, cons(a, ctx), ctx, single(x), ty, hbody, image);
                        Typing::cast_term(beta, Eq::symm(shape))
                    }
                    Function(g, (inner, shape)) => {
                        let ih = preservation(f, g, ctx, arr(domain, ty), hf, inner);
                        let app = Typing::apply_term(ih, hx);
                        Typing::cast_term(app, Eq::symm(shape))
                    }
                    Argument(y, (inner, shape)) => {
                        let ih = preservation(x, y, ctx, domain, hx, inner);
                        let app = Typing::apply_term(hf, ih);
                        Typing::cast_term(app, Eq::symm(shape))
                    }
                }
            }
        }
    }
}
