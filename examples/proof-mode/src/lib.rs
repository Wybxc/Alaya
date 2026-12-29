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

    pub fn copy_with(
        p: IProp,
        copy: proof!(entails(p, sep(p, p))),
    ) -> proof!(entails(p, sep(p, p))) {
        let hp = intro();
        let (a, b) = apply(copy, hp);
        frame(a, b)
    }
}
