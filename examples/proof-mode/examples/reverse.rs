//! Reversal of a linked list stored in an arena. Index zero is null.
//! The mathematical sequence records node identities, not just the length.
//! The caller can frame every slot outside the chain.
include!("../src/chain.rs");

#[alaya::spatial(xs)]
#[requires(chain::list(cells(nodes), nodes.len(), head, xs))]
#[ensures(chain::backwards(cells(nodes), nodes.len(), result, xs))]
#[using(chain::start)]
pub fn reverse(nodes: &mut [usize], mut head: usize) -> usize {
    let mut prev = 0;
    #[invariant(|done, todo| chain::split_list(cells(nodes), nodes.len(), prev, head, xs, done, todo))]
    #[decreases(chain::remaining(todo))]
    #[using(chain::advance, chain::finish)]
    while head != 0 {
        let rest = nodes[head];
        nodes[head] = prev;
        prev = head;
        head = rest;
    }
    prev
}

fn main() {}
