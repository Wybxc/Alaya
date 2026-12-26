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
}
