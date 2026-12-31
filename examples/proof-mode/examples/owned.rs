//! In-place reversal. The link occupies a known prefix even when T is opaque.
//! The caller retains the allocations and payloads as a disjoint frame.
include!("../src/chain.rs");

#[repr(C)]
pub struct Node<T> {
    pub next: Option<Box<Node<T>>>,
    pub value: T,
}
pub type Link<T> = Option<Box<Node<T>>>;
#[alaya::total]
#[alaya::spatial(xs)]
#[requires(chain::list(cells(head.next), address_limit(), head, xs))]
#[ensures(chain::backwards(cells(head.next), address_limit(), result, xs))]
#[using(chain::start)]
pub fn reverse<T>(mut head: Link<T>) -> Link<T> {
    let mut prev = None;
    #[invariant(|done, todo| chain::split_list(cells(head.next), address_limit(), prev, head, xs, done, todo))]
    #[decreases(chain::remaining(todo))]
    #[using(chain::advance, chain::finish)]
    while let Some(mut node) = head {
        head = node.next.take();
        node.next = prev;
        prev = Some(node);
    }
    prev
}

fn main() {}
