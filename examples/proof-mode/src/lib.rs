//! Resource proofs parameterized by the caller's assertion logic.

#[alaya::module]
pub mod resources {
    #[logic]
    fn pair(p: IProp, q: IProp) -> IProp {
        sep(p, q)
    }

    pub fn map_frame(
        p: IProp,
        q: IProp,
        r: IProp,
        step: proof!(entails(p, q)),
    ) -> proof!(entails(sep(p, r), sep(q, r))) {
        let (hp, hr) = intro();
        let hq = apply(step, hp);
        frame(hq, hr)
    }

    pub fn exchange(p: IProp, q: IProp) -> proof!(entails(sep(p, q), sep(q, p))) {
        let (hp, hq) = intro();
        frame(hq, hp)
    }

    /// Save a continuation which can use the postcondition and the frame once.
    pub fn prepare<X>(
        g: IProp,
        pre: IProp,
        kept: IProp,
        post: fn(X) -> IProp,
        next: fn(X) -> IProp,
        before: proof!(entails(g, sep(pre, kept))),
        after: fn(x: X) -> proof!(entails(sep(post(x), kept), next(x))),
    ) -> proof!(entails(g, sep(pre, all_of(|x: X| wand(post(x), next(x)))))) {
        let whole = intro();
        let (input, frame) = apply(before, whole);
        split(input, exact(input), {
            let x = intro_forall();
            let returned = intro_wand();
            let result = apply(after(x), (returned, frame));
            exact(result)
        })
    }

    pub fn forward(
        p: IProp,
        q: IProp,
        r: IProp,
        s: IProp,
        step: proof!(entails(p, q)),
    ) -> proof!(entails(sep(s, pair(r, p)), sep(s, pair(q, r)))) {
        let (hs, hr, hp) = intro();
        let out = apply(map_frame(p, q, r, step), (hp, hr));
        let (hq, kept) = destruct(out);
        frame(hs, hq, kept)
    }

    pub fn close(
        p: IProp,
        q: IProp,
        r: IProp,
    ) -> proof!(entails(sep(p, sep(r, wand(p, q))), sep(q, r))) {
        let (hp, hr, restore) = intro();
        let hq = apply(restore, hp);
        frame(hq, hr)
    }

    pub fn postpone(p: IProp, q: IProp) -> proof!(entails(p, wand(q, sep(q, p)))) {
        let hp = intro();
        let hq = intro_wand();
        frame(hq, hp)
    }

    pub fn branch(
        p: IProp,
        q: IProp,
        r: IProp,
        s: IProp,
        left: proof!(entails(p, q)),
        right: proof!(entails(r, q)),
    ) -> proof!(entails(sep(s, either(p, r)), sep(q, s))) {
        let (hs, h) = intro();
        cases(
            h,
            |hp| {
                let hq = apply(left, hp);
                frame()
            },
            |hr| {
                let hq = apply(right, hr);
                frame()
            },
        )
    }

    pub fn keep_fact(p: IProp, phi: Prop, h: proof!(phi)) -> proof!(entails(p, sep(p, pure(phi)))) {
        let hp = intro();
        let fact = embed(h);
        frame(hp, fact)
    }

    pub fn use_fact(
        p: IProp,
        q: IProp,
        phi: Prop,
        step: fn(h: proof!(phi)) -> proof!(entails(p, q)),
    ) -> proof!(entails(sep(p, pure(phi)), sep(q, pure(phi)))) {
        let (hp, hphi) = intro();
        let fact = learn(hphi);
        let hq = apply(step(fact), hp);
        frame()
    }

    pub fn copy_with(
        p: IProp,
        copy: proof!(entails(p, sep(p, p))),
    ) -> proof!(entails(p, sep(p, p))) {
        let hp = intro();
        let (a, b) = apply(copy, hp);
        frame(a, b)
    }

    #[logic]
    fn during<V>(ticket: IProp, field: fn(V) -> IProp, owner: fn(V) -> IProp, value: V) -> IProp {
        sep(
            field(value),
            all_of(|z: V| wand(sep(ticket, field(z)), owner(z))),
        )
    }

    pub fn finish<V>(
        ticket: IProp,
        field: fn(V) -> IProp,
        owner: fn(V) -> IProp,
        value: V,
    ) -> proof!(entails(
        sep(ticket, during(ticket, field, owner, value)),
        owner(value)
    )) {
        let (end, current, restore) = intro();
        let close = specialize(restore, value);
        let owned = apply(close, (end, current));
        exact(owned)
    }

    pub fn release<V>(
        field: fn(V) -> IProp,
        owner: fn(V) -> IProp,
        value: V,
    ) -> proof!(entails(during(emp(), field, owner, value), owner(value))) {
        let loan = intro();
        let owned = apply(finish(emp(), field, owner, value), ((), loan));
        exact(owned)
    }

    pub fn reborrow<V>(
        parent: IProp,
        child: IProp,
        owner: fn(V) -> IProp,
        field: fn(V) -> IProp,
        part: fn(V) -> IProp,
        value: V,
        focus: proof!(entails(field(value), during(child, part, field, value))),
    ) -> proof!(entails(
        during(parent, field, owner, value),
        during(child, part, |v: V| during(parent, field, owner, v), value)
    )) {
        let (current, parent_close) = intro();
        let (exposed, child_close) = apply(focus, current);
        split(exposed, exact(exposed), {
            let v = intro_forall();
            let (end, updated) = intro_wand();
            let close = specialize(child_close, v);
            let restored = apply(close, (end, updated));
            frame(restored, parent_close)
        })
    }

    pub fn distribute<V>(
        f: fn(V) -> IProp,
        r: IProp,
    ) -> proof!(entails(sep(r, some_of(f)), some_of(|v: V| sep(f(v), r)))) {
        let (hr, exists) = intro();
        let (v, hv) = unpack(exists);
        witness(v, frame(hv, hr))
    }
}
