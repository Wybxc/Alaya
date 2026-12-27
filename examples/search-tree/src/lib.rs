#[alaya::logic(id = "order.within")]
pub fn within(lo: Int, x: Int, hi: Int) -> Prop {
    lo <= x && x <= hi
}

#[alaya::module(definitions(within))]
pub mod order {
    fn singleton(
        lo: Int,
        hi: Int,
        x: Int,
        low: proof!(lo <= x),
        high: proof!(x <= hi),
    ) -> proof!(ordered(insert(x, empty()), lo, hi)) {
        let one = Bst::make(
            low,
            high,
            Bst::empty_ordered(lo, x),
            Bst::empty_ordered(x, hi),
        );
        transport(Eq::lift(Bst::start(x)), one)
    }

    #[decreases(t)]
    pub fn insert_ordered(
        t: Bst,
        lo: Int,
        hi: Int,
        x: Int,
        sorted: proof!(ordered(t, lo, hi)),
        low: proof!(lo <= x),
        high: proof!(x <= hi),
    ) -> proof!(ordered(insert(x, t), lo, hi)) {
        match t {
            Empty => singleton(low, high),
            Node(l, k, r) => {
                let ((lk, kh), (left, right)) = Bst::unpack(sorted);
                match Int::le_cases(x, k) {
                    Ordered(xk) => {
                        let sub = insert_ordered(left, low, xk);
                        let tree = Bst::make(lk, kh, sub, right);
                        transport(Eq::lift(Bst::left(x, l, k, r, xk)), tree)
                    }
                    Reversed(kx) => {
                        let sub = insert_ordered(right, Int::le_of_lt(kx), high);
                        let tree = Bst::make(lk, kh, left, sub);
                        transport(Eq::lift(Bst::right(x, l, k, r, kx)), tree)
                    }
                }
            }
        }
    }

    pub fn range(
        lo: Int,
        x: Int,
        hi: Int,
        a: proof!(lo <= x),
        b: proof!(x <= hi),
    ) -> proof!(within(lo, x, hi)) {
        unfold(within, (a, b))
    }
}
