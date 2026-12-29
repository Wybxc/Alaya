#[alaya::module]
pub mod calculations {
    pub fn chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: proof!(a <= b),
        bc: proof!(b <= c),
        cd: proof!(c <= d),
    ) -> proof!(a <= d) {
        calc! {
            a <= b => ab;
            b <= c => bc;
            c <= d => cd;
        }
    }

    pub fn through<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        x: A,
        hx: proof!(r(x)),
        step: fn(a: A, h: proof!(r(a))) -> proof!(s(a)),
    ) -> proof!(s(x)) {
        step(hx)
    }

    pub fn twice<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        t: fn(A) -> Prop,
        x: A,
        hx: proof!(r(x)),
        first: fn(a: A, h: proof!(r(a))) -> proof!(s(a)),
        second: fn(a: A, h: proof!(s(a))) -> proof!(t(a)),
    ) -> proof!(t(x)) {
        let hs = through(hx, first);
        through(hs, second)
    }
}
