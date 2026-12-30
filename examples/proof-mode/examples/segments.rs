//! Parametric in the heap model, node type, label type, and the assertion
//! describing a single edge. No affinity or persistence is assumed.
#[alaya::module]
pub mod segments {
    #[logic]
    pub fn segment<X, T>(cell: fn(X, T, X) -> IProp, x: X, y: X, xs: List<T>) -> IProp {
        match xs {
            Nil => empty(x == y),
            Cons(a, tail) => some_of(|next: X| sep(cell(x, a, next), segment(cell, next, y, tail))),
        }
    }

    #[decreases(xs)]
    pub fn join_segments<X, T>(
        cell: fn(X, T, X) -> IProp,
        x: X,
        y: X,
        z: X,
        xs: List<T>,
        ys: List<T>,
    ) -> proof!(entails(
        sep(segment(cell, x, y, xs), segment(cell, y, z, ys)),
        segment(cell, x, z, append(xs, ys))
    )) {
        match xs {
            Nil => |(left, right)| {
                let end = unfold(left);
                let same = learn(end);
                rewrite(List::nil_append(ys), rewrite(same, right))
            },
            Cons(item, tail) => |(left, right)| {
                let opened = unfold(left);
                let (next, (first, rest)) = unpack(opened);
                let ih = join_segments(cell, next, y, z, tail, ys);
                let suffix = apply(ih, rest, right);
                rewrite(
                    List::cons_append(item, tail, ys),
                    fold(witness(next, (first, suffix))),
                )
            },
        }
    }

    /// The cut address is a logical witness, never a computed pointer.
    #[decreases(xs)]
    pub fn cut_at<X, T>(
        cell: fn(X, T, X) -> IProp,
        x: X,
        z: X,
        xs: List<T>,
        ys: List<T>,
    ) -> proof!(entails(
        segment(cell, x, z, append(xs, ys)),
        some_of(|m: X| sep(segment(cell, x, m, xs), segment(cell, m, z, ys)))
    )) {
        match xs {
            Nil => |whole| {
                let suffix = rewrite(List::nil_append(ys), whole);
                witness(x, split((), fold(empty_by(Eq::refl(x))), suffix))
            },
            Cons(item, tail) => |whole| {
                let known = rewrite(List::cons_append(item, tail, ys), whole);
                let opened = unfold(known);
                let (next, (first, rest)) = unpack(opened);
                let parts = apply(cut_at(cell, next, z, tail, ys), rest);
                let (m, (prefix, suffix)) = unpack(parts);
                witness(
                    m,
                    split(
                        (first, prefix),
                        fold(witness(next, (first, prefix))),
                        suffix,
                    ),
                )
            },
        }
    }

    /// Keep the prefix inside a continuation for a replacement suffix.
    pub fn focus<X, T>(
        cell: fn(X, T, X) -> IProp,
        x: X,
        z: X,
        xs: List<T>,
        ys: List<T>,
    ) -> proof!(entails(
        segment(cell, x, z, append(xs, ys)),
        some_of(|m: X| sep(
            segment(cell, m, z, ys),
            all_of(|ws: List<T>| wand(
                segment(cell, m, z, ws),
                segment(cell, x, z, append(xs, ws))
            ))
        ))
    )) {
        |whole| {
            let parts = apply(cut_at(cell, x, z, xs, ys), whole);
            let (m, (prefix, suffix)) = unpack(parts);
            witness(
                m,
                split(suffix, suffix, {
                    let ws = intro_forall();
                    let replacement = intro_wand();
                    let rebuilt = apply(join_segments(cell, x, m, z, xs, ws), prefix, replacement);
                    rebuilt
                }),
            )
        }
    }
}

fn main() {}
