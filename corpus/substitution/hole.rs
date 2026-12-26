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
                transport(Eq::lift(Tm::sub_var(sigma, i)), image)
            }
            Abs(a, body) => {
                let (b, (arrow, hbody)) = Typing::abs_inv(ht);
                let lifted: proof!(env(cons(a, src), cons(a, dst), up(sigma))) = Typing::lift(hs);
                let under: proof!(typed(cons(a, dst), sub(up(sigma), body), b)) =
                    substitution(hbody, lifted);
                let lam = Typing::abstract_term(under);
                let conclusion = calc! {
                    typed(dst, sub(sigma, term), ty)
                        == typed(dst, abs(a, sub(up(sigma), body)), ty)
                        => Eq::lift(Tm::sub_abs(sigma, a, body));
                    _ == typed(dst, abs(a, sub(up(sigma), body)), arr(a, b)) => Eq::lift(hole(ty == arr(a, b)));
                };
                transport(conclusion, lam)
            }
            App(f, x) => {
                let (domain, (hf, hx)) = Typing::app_inv(ht);
                let left: proof!(typed(dst, sub(sigma, f), arr(domain, ty))) = substitution(hf, hs);
                let right: proof!(typed(dst, sub(sigma, x), domain)) = substitution(hx, hs);
                let app = Typing::apply_term(left, right);
                transport(Eq::lift(Tm::sub_app(sigma, f, x)), app)
            }
        }
    }
}
