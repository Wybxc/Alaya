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

    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: Exists<{ |a: A| r(a) }>,
        step: fn(x: A, hx: Proof<{ r(x) }>) -> Proof<{ s(x) }>,
    ) -> Exists<{ |a: A| s(a) }> {
        let (a, ha) = found;
        let hs = step(a, ha);
        (a, hs)
    }

    pub fn two_steps(n: Int) -> Exists<{ |b: Int| n + 1 < b }> {
        #[using(Int::lt_add_one)]
        fn greater(start: Int) -> Exists<{ |a: Int| start < a }> {
            (start + 1, Int::lt_add_one(start))
        }

        let (a, ha) = greater(n);
        let (b, hb) = greater(a);
        #[using(ha, Int::next_le_of_lt)]
        let first = Int::next_le_of_lt(n, a, ha);
        #[using(first, hb, Int::lt_of_le_of_lt)]
        let bound = Int::lt_of_le_of_lt(n + 1, a, b, first, hb);
        (b, bound)
    }
}
