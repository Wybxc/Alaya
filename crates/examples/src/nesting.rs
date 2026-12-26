#[svr_proof::module]
pub mod nesting {
    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    ) -> exists!(x: A, s(x)) {
        let (a, ha) = found;
        (a, step(ha))
    }

    pub fn compose<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        t: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        first: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
        second: fn(x: A, hx: proof!(s(x))) -> proof!(t(x)),
    ) -> exists!(x: A, t(x)) {
        map(found, |x, hx| {
            let hs = first(hx);
            second(hs)
        })
    }

    pub fn by_cases<A>(
        a: A,
        b: A,
        c: A,
        p: Prop,
        q: Prop,
        split: proof!(Or(p, q)),
        left: fn(h: proof!(p)) -> proof!(a == b),
        right: fn(h: proof!(q)) -> proof!(a == b),
        next: proof!(b == c),
    ) -> proof!(a == c) {
        Eq::trans(
            match proof::or(split) {
                Left(hp) => left(hp),
                Right(hq) => right(hq),
            },
            next,
        )
    }

    pub fn strengthen<A>(p: Prop, h: proof!(p)) -> fn(x: A) -> proof!(And(x == x, p)) {
        |x| (Eq::refl(x), h)
    }
}
