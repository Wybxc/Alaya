#[alaya::module]
pub mod policy {
    #[logic]
    pub fn kept(at: fn(Int, Int) -> IProp, n: Int, h: Int, xs: List<Int>, k: Int, v: Int) -> IProp {
        sep(chain::list(at, n, h, xs), at(k, v))
    }

    pub fn restore(
        at: fn(Int, Int) -> IProp,
        n: Int,
        h: Int,
        xs: List<Int>,
    ) -> proof!(entails(
        chain::backwards(at, n, h, reverse(xs)),
        chain::list(at, n, h, xs)
    )) {
        |all| {
            let twice = unfold(all);
            let same = structural::reverse_reverse(xs);
            let original = rewrite(same, twice);
            original
        }
    }
}

#[alaya::spatial(xs, v)]
#[requires(policy::kept(cells(nodes), nodes.len(), head, xs, k, v))]
#[ensures(policy::kept(cells(nodes), nodes.len(), result, xs, k, v))]
#[allow(unused_variables)]
pub fn roundtrip(nodes: &mut [usize], head: usize, k: usize) -> usize {
    let changed = arena::reverse(nodes, head);
    let out = arena::reverse(nodes, changed);
    alaya::proof! {
        checkpoint!(arena::chain::list(cells(nodes), nodes.len(), out, xs), policy::restore);
    }
    out
}

#[alaya::total]
#[alaya::spatial(xs)]
#[requires(arena::chain::list(cells(head.next), address_limit(), head, xs))]
#[ensures(arena::chain::list(cells(head.next), address_limit(), result, xs))]
pub fn restore_owned<T>(head: arena::owned::Link<T>) -> arena::owned::Link<T> {
    let changed = arena::owned::reverse(head);
    let out = arena::owned::reverse(changed);
    alaya::proof! {
        checkpoint!(arena::chain::list(cells(out.next), address_limit(), out, xs), policy::restore);
    }
    out
}
