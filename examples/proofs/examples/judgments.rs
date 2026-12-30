//! Two judgments defined in ordinary higher-order logic, with no BI import.
//! An ordered context fixes both boundaries of a word. A pair of claims
//! about possible outcomes can use sets that overlap, even completely.

#[alaya::module]
pub mod ordered {
    #[logic]
    pub fn framed<A>(left: List<A>, right: List<A>, p: fn(List<A>) -> Prop, word: List<A>) -> Prop {
        Exists(|payload: List<A>| word == append(left, append(payload, right)) && p(payload))
    }

    /// Strengthen the description of the middle word without moving it.
    pub fn classify<A>(
        left: List<A>,
        right: List<A>,
        word: List<A>,
        p: fn(List<A>) -> Prop,
        q: fn(List<A>) -> Prop,
        packet: proof!(framed(left, right, p, word)),
        step: fn(x: List<A>, h: proof!(p(x))) -> proof!(q(x)),
    ) -> proof!(framed(left, right, q, word)) {
        let (body, (shape, valid)) = unfold(packet);
        let result = step(body, valid);
        fold((body, (shape, result)))
    }

    /// Exactly one of the two derivations is required in each case.
    pub fn alternatives<A>(
        left: List<A>,
        right: List<A>,
        word: List<A>,
        p: fn(List<A>) -> Prop,
        q: fn(List<A>) -> Prop,
        a: Prop,
        b: Prop,
        packet: proof!(framed(left, right, p, word)),
        choice: proof!(a || b),
        first: fn(x: List<A>, mode: proof!(a), h: proof!(p(x))) -> proof!(q(x)),
        second: fn(x: List<A>, mode: proof!(b), h: proof!(p(x))) -> proof!(q(x)),
    ) -> proof!(framed(left, right, q, word)) {
        match proof::or(choice) {
            Left(mode) => classify(left, right, word, p, q, packet, |x, h| first(x, mode, h)),
            Right(mode) => classify(left, right, word, p, q, packet, |x, h| second(x, mode, h)),
        }
    }
}

#[alaya::module]
pub mod outcomes {
    #[logic]
    pub fn covers<A>(out: fn(A) -> Prop, left: fn(A) -> Prop, right: fn(A) -> Prop) -> Prop {
        Forall(|r: A| Imp(out(r), left(r) || right(r)) && Imp(left(r) || right(r), out(r)))
    }

    #[logic]
    pub fn both<A>(
        out: fn(A) -> Prop,
        p: fn(fn(A) -> Prop) -> Prop,
        q: fn(fn(A) -> Prop) -> Prop,
    ) -> Prop {
        Exists(|left: fn(A) -> Prop| {
            Exists(|right: fn(A) -> Prop| covers(out, left, right) && (p(left) && q(right)))
        })
    }

    /// Both parts of the union may be the entire set.
    pub fn overlap<A>(
        out: fn(A) -> Prop,
        p: fn(fn(A) -> Prop) -> Prop,
        known: proof!(p(out)),
    ) -> proof!(both(out, p, p)) {
        let same: proof!(covers(out, out, out)) = fold(forall(|r: A| {
            (
                imply(out(r), |h| Or::left(h)),
                imply(out(r) || out(r), |choice| match proof::or(choice) {
                    Left(a) => a,
                    Right(b) => b,
                }),
            )
        }));
        fold((out, (out, (same, (known, known)))))
    }

    #[logic]
    pub fn exact<A>(x: A, out: fn(A) -> Prop) -> Prop {
        out == (|v: A| v == x)
    }

    /// Even when x and y coincide, each claim describes exactly one result.
    pub fn either_value<A>(
        x: A,
        y: A,
    ) -> proof!(both(
        |v: A| v == x || v == y,
        |s: fn(A) -> Prop| exact(x, s),
        |s: fn(A) -> Prop| exact(y, s)
    )) {
        let first = |v: A| v == x;
        let second = |v: A| v == y;
        let combined = |v: A| v == x || v == y;
        let union: proof!(covers(combined, first, second)) = fold(forall(|r: A| {
            (
                imply(r == x || r == y, |h| h),
                imply(r == x || r == y, |h| h),
            )
        }));
        fold((
            first,
            (
                second,
                (union, (fold(Eq::refl(first)), fold(Eq::refl(second)))),
            ),
        ))
    }
}
