#[svr_proof::module]
pub mod calculations {
    pub fn chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: Proof<{ a <= b }>,
        bc: Proof<{ b <= c }>,
        cd: Proof<{ c <= d }>,
    ) -> Proof<{ a <= d }> {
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
        hx: Proof<{ r(x) }>,
        step: fn(a: A, h: Proof<{ r(a) }>) -> Proof<{ s(a) }>,
    ) -> Proof<{ s(x) }> {
        step(hx)
    }

    pub fn twice<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        t: fn(A) -> Prop,
        x: A,
        hx: Proof<{ r(x) }>,
        first: fn(a: A, h: Proof<{ r(a) }>) -> Proof<{ s(a) }>,
        second: fn(a: A, h: Proof<{ s(a) }>) -> Proof<{ t(a) }>,
    ) -> Proof<{ t(x) }> {
        let hs = through(hx, first);
        through(hs, second)
    }
}
