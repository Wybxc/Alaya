#[alaya::module]
pub mod compare {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        ab.trans(bc)
    }

    pub fn unpack<A>(r: fn(A) -> Prop, h: exists!(x: A, r(x))) -> exists!(x: A, r(x)) {
        h
    }

    pub fn either(p: Prop, q: Prop, h: proof!(p || q)) -> proof!(p || q) {
        h
    }

    pub fn identity() -> proof!(Forall(|p: Prop| p ==> p)) {
        forall(|p: Prop| imply(p, |h| h))
    }
}
