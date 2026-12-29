# Try the same ideas on a new client

A chain stores opaque counters. Run [`twice`](calls.md) on the counter
at position `k`. Return the number of successful advances, preserve
every other counter and keep the original head pointer. No counter
values need to be distinct.

This combines a recursive program, a user predicate, a higher-order
contract and a returned value. Try it after reading the individual
proofs. Which facts still have to be written by hand?

## A representation shared with the caller

`Slot(s,x)` owns a link slot `s` containing pointer `x`. A non-null node
has a counter field governed by `C` and a next slot. `Node(x)` owns
the rest of that allocation. Use the [segment definition](segments.md)
with the following cell and name the slot separately.

```text
cell(x,n,q)    = Node(x) ∗ C(x.counter,n) ∗ Slot(x.next,q)
Chain(s,x,ns)  = Slot(s,x) ∗ list(x,ns)
```

Thus a nonempty `Chain(s,x,h :: tail)` opens to a next address `q` and
the group `Slot(s,x) ∗ Node(x) ∗ C(x.counter,h) ∗ Chain(x.next,q,tail)`.
The mutable reference in the program gives access to a slot. Logical
addresses such as `q` are local witnesses.

## The program and the argument

```text
twice_at(s: &mut Link, k: usize, f: fn(&mut Counter) -> bool) -> u8
    given advance : proof of Advance(f,C)
    requires value(k) = length(pre)
    requires Chain(s,x,pre ++ (n :: post))
    ensures  Chain(s,x,pre ++ ((n + value(result)) :: post))
    ensures  value(result) ≤ 2
    decreases value(k)

    proof { show the chain is nonempty by cases on pre }
    let node = s.as_deref_mut().unwrap()
    if k == 0 {
        proof { show pre = [] by its length }
        return twice(&mut node.counter, f)
    }

    proof {
        obtain h, tail with pre = h :: tail by its positive length
        show value(k) - 1 = length(tail) by the length equation
    }
    return twice_at(&mut node.next, k - 1, f)
```

The nonempty chain justifies `unwrap` before either branch. The second
branch gives a safe subtraction and a strict decrease. Assume the
ordinary safe access rules for a mutable owning link and sufficient
stack for the finite recursion.

## Expand the two returns

At index zero the opened counter is `C(x.counter,n)`. Use `twice`
with everything else held aside. For **every** result `r` it returns
`C(x.counter,n + value(r))` and the bound. Reassemble the node with its
unchanged next slot and suffix. The original `Slot(s,x)` is still present.

At a positive index the opened counter is `C(x.counter,h)`. The recursive
call gets `Chain(x.next,q,tail ++ (n :: post))`. Its contract returns
the following assertion and the bound for every `r`.

```text
Chain(x.next,q,tail ++ ((n + value(r)) :: post))
```

Keep `Slot(s,x)`, `Node(x)` and `C(x.counter,h)` through that call.
Folding the node gives the desired chain by the equation for `++` on
`h :: tail`. Each call must return its loan before the containing node
can be reassembled. No success count has been assumed.

## Check a plausible mistake

In the positive branch call `twice(&mut node.counter, f)` on the
current node. Take `[4,4]`, index one and the saturating provider.
The result is still `2`, the head pointer is unchanged, and the sum is
correct. Both calls are legal. The first unjustified claim is the
attempt to reassemble the specified list on return.

```text
                     first counter     second counter    returned count
required for r       4                 4 + value(r)      r ≤ 2
supplied for r       4 + value(r)      4                 r ≤ 2
counterexample       6                 4                 r = 2
```

The postcondition needs `[4,6]` in that run. For `r = 0` the rows
coincide. A caller must handle all permitted results, even when one
result would let a faulty program pass.

**What this adds.** The [cut in a segment](segments.md#find-the-cut)
already proves that a boundary exists. It supplies no mutable reference
to that boundary. The program gets there through checked field accesses.
An explanation of an inferred frame has to identify both the field
passed to this call and the other fields restored on **every** return.
