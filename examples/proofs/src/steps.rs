#[alaya::module]
pub mod steps {
    pub fn chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: proof!(a <= b),
        bc: proof!(b <= c),
        cd: proof!(c <= d),
    ) -> proof!(a <= d) {
        let ac = ab.trans(bc);
        ac.trans(cd)
    }

    pub fn strict(
        a: Int,
        b: Int,
        c: Int,
        ab: proof!(a <= b),
        bc: proof!(b < c),
    ) -> proof!(And(a < c, b < c)) {
        (ab.trans(bc), bc)
    }

    pub fn map_back<A, B>(
        f: fn(A) -> B,
        a: A,
        b: A,
        c: A,
        ab: proof!(a == b),
        bc: proof!(b == c),
    ) -> proof!(f(c) == f(a)) {
        let ac = ab.trans(bc);
        assert!(c == a, ac.symm());
        Eq::refl(f).congr(ac.symm())
    }

    pub fn lift(p: Prop, hp: proof!(p)) -> fn(x: Nat, h: proof!(x == x)) -> proof!(p) {
        |x, h| {
            assert!(x == x, h);
            hp
        }
    }

    pub fn pointwise(
        f: fn(Nat) -> Int,
        g: fn(Nat) -> Int,
        h: fn(n: Nat) -> proof!(f(n) == g(n)),
    ) -> proof!((|x: Nat| f(x)) == (|x: Nat| g(x))) {
        funext(|n: Nat| h(n))
    }

    pub fn reduce(a: Nat, b: Nat, h: proof!((|x: Nat| x)(a) == b)) -> proof!(a == b) {
        normalize(h, 8)
    }

    pub fn decide(
        p: Prop,
        q: Prop,
        r: Prop,
        yes: proof!(Imp(p, q)),
        no: proof!(Imp(Imp(p, False), r)),
        to_q: proof!(Imp(r, q)),
    ) -> proof!(q) {
        #[given(hp, hn)]
        if p { yes(hp) } else { to_q(no(hn)) }
    }
}
