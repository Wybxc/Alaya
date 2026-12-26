#[svr_proof::module]
pub mod functions {
    pub fn trans<A>(
        a: A,
        b: A,
        c: A,
        ab: Proof<{ a == b }>,
        bc: Proof<{ b == c }>,
    ) -> Proof<{ a == c }> {
        Eq::trans(ab, bc)
    }

    pub fn unpack<A>(
        r: fn(A) -> Prop,
        found: Exists<{ |a: A| r(a) }>,
    ) -> Exists<{ |a: A| r(a) }> {
        found
    }

    pub fn apply<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        a: A,
        ha: Proof<{ r(a) }>,
        step: fn(x: A, hx: Proof<{ r(x) }>) -> Proof<{ s(x) }>,
    ) -> Proof<{ s(a) }> {
        step(a, ha)
    }
}
