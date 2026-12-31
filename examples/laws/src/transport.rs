#[alaya::module]
pub mod lambda {
    pub fn substitution(
        term: Tm,
        src: List<Tp>,
        dst: List<Tp>,
        sigma: fn(Nat) -> Tm,
        ty: Tp,
        ht: proof!(typed(src, term, ty)),
        hs: proof!(env(src, dst, sigma)),
    ) -> proof!(typed(dst, Tm::sub(sigma, term), ty)) {
        match term {
            Var(i) => {
                let image = Typing::image(hs, Typing::var_inv(ht));
                image.rewrite(Tm::sub_var())
            }
            Abs(a, body) => {
                let (b, arrow, hbody) = Typing::abs_inv(ht);
                let lifted: proof!(env(cons(a, src), cons(a, dst), up(sigma))) = Typing::lift(hs);
                let under = substitution(hbody, lifted);
                let lam = Typing::abstract_term(under);
                lam.rewrite(Tm::sub_abs(), arrow)
            }
            App(f, x) => {
                let (domain, hf, hx) = Typing::app_inv(ht);
                let left = substitution(hf, hs);
                let right = substitution(hx, hs);
                let app = Typing::apply_term(left, right);
                app.rewrite(Tm::sub_app())
            }
        }
    }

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
                let (b, arrow, hbody) = Typing::abs_inv(ht);
                let (next, inner, shape) = Step::body(reduces);
                let ih = preservation(hbody, inner);
                let lam = Typing::abstract_term(ih);
                lam.rewrite(shape, arrow)
            }
            App(f, x) => {
                let (domain, hf, hx) = Typing::app_inv(ht);
                match Step::application(reduces) {
                    Beta(a, body, redex, shape) => {
                        let function: proof!(typed(ctx, abs(a, body), arr(domain, ty))) =
                            hf.rewrite(redex);
                        let (domain_eq, hbody) = Typing::arrow_inv(function);
                        let argument: proof!(typed(ctx, x, a)) =
                            hx.rewrite(domain_eq);
                        let image = Typing::singleton(argument);
                        let beta = substitution(hbody, image);
                        beta.rewrite(shape)
                    }
                    Function(g, inner, shape) => {
                        let ih = preservation(hf, inner);
                        let app = Typing::apply_term(ih, hx);
                        app.rewrite(shape)
                    }
                    Argument(y, inner, shape) => {
                        let ih = preservation(hx, inner);
                        let app = Typing::apply_term(hf, ih);
                        app.rewrite(shape)
                    }
                }
            }
        }
    }
}
