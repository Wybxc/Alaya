#[svr_proof::module]
pub mod steps {
    pub fn bridge<A>(
        a: A,
        b: A,
        c: A,
        p: Prop,
        yes: fn(h: proof!(p)) -> proof!(a == b),
        no: fn(h: proof!(Imp(p, False))) -> proof!(a == b),
        bc: proof!(b == c),
    ) -> proof!(a == c) {
        Eq::trans(
            {
                #[given(hp, hn)]
                if p { yes(hp) } else { no(hn) }
            },
            bc,
        )
    }

    pub fn via<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    ) -> exists!(x: A, s(x)) {
        Exists::elim(
            found,
            |x, hx| {
                let got = step(hx);
                (x, got)
            },
            Exists(|y: A| s(y)),
        )
    }

    pub fn both<A>(
        f: fn(A) -> A,
        g: fn(A) -> A,
        a: A,
        b: A,
        fg: proof!(f == g),
        ab: proof!(a == b),
    ) -> proof!(And(f(a) == g(b), b == a)) {
        let result = Eq::congr(fg, ab);
        let pair = (result, Eq::symm(ab));
        pair
    }

    pub fn siblings<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        first: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
        back: fn(x: A, hx: proof!(s(x))) -> proof!(r(x)),
    ) -> proof!(And(
        Forall(|x: A| Imp(r(x), s(x))),
        Forall(|x: A| Imp(s(x), r(x)))
    )) {
        (|x, hx| first(hx), |x, hx| back(hx))
    }

    pub fn strengthen<A>(p: Prop, h: proof!(p)) -> fn(x: A) -> proof!(And(x == x, p)) {
        |x| (Eq::refl(x), h)
    }

    pub fn at_value<A>(p: Prop, v: A, h: proof!(p)) -> proof!(And(v == v, p)) {
        let law: fn(q: Prop, hq: proof!(q)) -> fn(y: A) -> proof!(And(y == y, q)) = strengthen;
        let every = law(p, h);
        every(v)
    }
}
