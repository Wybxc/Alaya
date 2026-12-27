//! Use a local mathematical vocabulary in ordinary proofs. No solver is needed.
pub mod vocabulary {
    #[alaya::logic]
    pub fn below(x: Int, bound: Int) -> Prop {
        x <= bound
    }

    #[alaya::logic(definitions(below))]
    pub fn bounded(a: Int, b: Int, top: Int) -> Prop {
        below(a, top) && below(b, top)
    }
}

use vocabulary::below;

#[alaya::module(definitions(below, vocabulary::bounded))]
pub mod bounds {
    #[logic]
    fn singleton<A>(x: A) -> List<A> {
        cons(x, nil())
    }

    pub fn prepend<A>(x: A, xs: List<A>) -> proof!(singleton(x).append(xs) == cons(x, xs)) {
        calc! {
            singleton(x).append(xs) == cons(x, nil().append(xs)) by List::cons_append();
            _ == cons(x, xs) by List::nil_append();
        }
    }

    pub fn from_le(a: Int, b: Int, h: proof!(a <= b)) -> proof!(below(a, b)) {
        unfold(below, h)
    }

    pub fn together(
        a: Int,
        b: Int,
        top: Int,
        left: proof!(below(a, top)),
        right: proof!(below(b, top)),
    ) -> proof!(bounded(a, b, top)) {
        unfold(bounded, (left, right))
    }
}
