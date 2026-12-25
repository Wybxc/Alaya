#[logic]
fn transform<A, B>(f: Fn<A, B>, xs: List<A>) -> List<B> {
    List::map::<A, B>(f, xs)
}

#[theorem]
fn assoc<A>(xs: List<A>, ys: List<A>, zs: List<A>) -> Prop {
    List::append::<A>(List::append::<A>(xs, ys), zs)
        == List::append::<A>(xs, List::append::<A>(ys, zs))
}
