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
    ) -> proof!(empty().insert(x).ordered(lo, hi)) {
        let one = Bst::make(
            low,
            high,
            Bst::empty_ordered(lo, x),
            Bst::empty_ordered(x, hi),
        );
        one.rewrite(Bst::start())
    }

    pub fn insert_ordered(
        t: Bst,
        lo: Int,
        hi: Int,
        x: Int,
        sorted: proof!(t.ordered(lo, hi)),
        low: proof!(lo <= x),
        high: proof!(x <= hi),
    ) -> proof!(t.insert(x).ordered(lo, hi)) {
        match t {
            Empty => singleton(low, high),
            Node(l, k, r) => {
                let ((lk, kh), (left, right)) = Bst::unpack(sorted);
                match Int::le_cases(x, k) {
                    Ordered(xk) => {
                        let sub = insert_ordered(left, low, xk);
                        let tree = Bst::make(lk, kh, sub, right);
                        tree.rewrite(Bst::left(xk))
                    }
                    Reversed(kx) => {
                        let sub = insert_ordered(right, Int::le_of_lt(kx), high);
                        let tree = Bst::make(lk, kh, left, sub);
                        tree.rewrite(Bst::right(kx))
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

// Clients that only rescale keys need no tree induction certificate.
#[alaya::module]
pub mod keys {
    pub fn scale_bounds(
        lo: Int,
        x: Int,
        hi: Int,
        k: Int,
        low: proof!(lo <= x),
        high: proof!(x <= hi),
        positive: proof!(0 <= k),
    ) -> proof!(lo * k <= x * k && x * k <= hi * k) {
        (
            Int::scale_mono(low, positive),
            Int::scale_mono(high, positive),
        )
    }
}
