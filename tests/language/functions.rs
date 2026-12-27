#[alaya::module]
pub mod functions {
    pub fn apply<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        a: A,
        ha: proof!(r(a)),
        step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    ) -> proof!(s(a)) {
        step(a, ha)
    }

    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: exists!(a: A, r(a)),
        step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    ) -> exists!(a: A, s(a)) {
        let (a, ha) = found;
        let hs = step(a, ha);
        (a, hs)
    }

    pub fn two_steps(n: Int) -> exists!(b: Int, n + 1 < b) {
        fn greater(start: Int) -> exists!(a: Int, start < a) {
            (start + 1, Int::lt_add_one(start))
        }

        let (a, ha) = greater(n);
        let (b, hb) = greater(a);
        let first = Int::next_le_of_lt(ha);
        let bound = Int::lt_of_le_of_lt(first, hb);
        (b, bound)
    }
}
