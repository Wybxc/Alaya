#[svr_proof::module]
pub mod functions {
    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: Exists<{ |a: A| r(a) }>,
        step: fn(x: A, hx: Proof<{ r(x) }>) -> Proof<{ s(x) }>,
    ) -> Exists<{ |a: A| s(a) }> {
        let (a, ha) = found;
        let hs = step(a, auto());
        (a, hs)
    }
}
