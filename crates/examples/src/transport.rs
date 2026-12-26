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
                let image: proof!(typed(dst, sigma(i), ty)) =
                    Typing::image(hs, Typing::var_inv(ht));
                transport(Eq::lift(Tm::sub_var(sigma, i)), image)
            }
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let lifted: proof!(env(cons(a, src), cons(a, dst), up(sigma))) = Typing::lift(hs);
                let under: proof!(typed(cons(a, dst), sub(up(sigma), body), b)) =
                    substitution(hbody, lifted);
                let lam: proof!(typed(dst, abs(a, sub(up(sigma), body)), arr(a, b))) =
                    Typing::abstract_term(under);
                transport(Eq::lift(Tm::sub_abs(sigma, a, body), arrow), lam)
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                let left: proof!(typed(dst, sub(sigma, f), arr(domain, ty))) = substitution(hf, hs);
                let right: proof!(typed(dst, sub(sigma, x), domain)) = substitution(hx, hs);
                let app: proof!(typed(dst, app(sub(sigma, f), sub(sigma, x)), ty)) =
                    Typing::apply_term(left, right);
                transport(Eq::lift(Tm::sub_app(sigma, f, x)), app)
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
            Var(i) => False::elim(Step::no_var(reduces)),
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let (next, (inner, shape)) = Step::body(reduces);
                let ih: proof!(typed(cons(a, ctx), next, b)) = preservation(hbody, inner);
                let lam: proof!(typed(ctx, abs(a, next), arr(a, b))) = Typing::abstract_term(ih);
                transport(Eq::lift(shape, arrow), lam)
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                match Step::application(reduces) {
                    Beta(a, body, (redex, shape)) => {
                        let function: proof!(typed(ctx, abs(a, body), arr(domain, ty))) =
                            transport(Eq::lift(Eq::symm(redex)), hf);
                        let (domain_eq, hbody) = Typing::arrow_inv(function);
                        let argument: proof!(typed(ctx, x, a)) =
                            transport(Eq::lift(Eq::symm(domain_eq)), hx);
                        let image = Typing::singleton(argument);
                        let beta: proof!(typed(ctx, sub(single(x), body), ty)) =
                            substitution(hbody, image);
                        transport(Eq::lift(shape), beta)
                    }
                    Function(g, (inner, shape)) => {
                        let ih: proof!(typed(ctx, g, arr(domain, ty))) = preservation(hf, inner);
                        let app: proof!(typed(ctx, app(g, x), ty)) = Typing::apply_term(ih, hx);
                        transport(Eq::lift(shape), app)
                    }
                    Argument(y, (inner, shape)) => {
                        let ih: proof!(typed(ctx, y, domain)) = preservation(hx, inner);
                        let app: proof!(typed(ctx, app(f, y), ty)) = Typing::apply_term(hf, ih);
                        transport(Eq::lift(shape), app)
                    }
                }
            }
        }
    }
}
