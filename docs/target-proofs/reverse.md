# Reverse the original nodes

Return the same nodes in the opposite order, even when several nodes
carry equal values. Can an author write the list argument once and leave
each field transfer to the verifier?

A link is an optional owning box. Each node has an immutable payload and
a mutable next link. For this proof, the items in
[`list(link,items)`](segments.md#what-a-segment-owns) are pairs of a
node identity and its payload. `None` denotes `null`. The item sequence
is a mathematical snapshot, so no Rust copy of a payload is required.
In the program below the type of a link is abbreviated to `Link`.

## What the author writes

```text
reverse(mut head: Link) -> Link
    requires list(head, xs)
    ensures  list(result, rev(xs))

    let mut prev = None
    while let Some(mut node) = head.take()
        invariant ∃ done todo.
            ⟦xs = rev(done) ++ todo⟧ ∗ list(prev,done) ∗ list(head,todo)
        decreases length(todo)
    {
        head = node.next.take()
        node.next = prev
        prev = Some(node)

        proof {
            name the incoming todo as a :: rest
            let step = move_one(done, a, rest)
            show xs = rev(a :: done) ++ rest
                using the incoming equation and step
            use a :: done and rest for the next iteration
        }
    }

    proof {
        show xs = rev(done) by the exit equation and append_nil
        show done = rev(xs) by this equality and involution(done)
    }
    return prev
```

The witnesses `done` and `todo` belong to a visit to the loop header.
The measure uses that same `todo`. At exit, `done` belongs to the
last visit. Only facts justified by the failed test remain available.
The [equations](lists.md) are independent of ownership.

## What must justify the short proof

Use the usual safe operations on owning links. `take` returns the old
link and leaves `None` in its slot. Moving an owning link transfers its
chain. Installing a link in an empty slot has no old chain to destroy.

1. Initially choose `done = []` and `todo = xs`. The empty chain at
   `prev` and the input chain establish the two spatial assertions.
2. Success of `head.take()` exposes a node `p` with item `a` and next
   link `q`. The old sequence is `a :: rest`. The rest of that chain
   and the previous chain are disjoint.
3. The three assignments have the following effect on the owned nodes.
   Local variable slots are omitted.

```text
on entry to the body       cell(p,a,q)    ∗ list(q,rest) ∗ list(prev,done)
after node.next.take()     cell(p,a,null) ∗ list(head,rest) ∗ list(prev,done)
after node.next = prev     cell(p,a,v)    ∗ list(head,rest) ∗ list(v,done)
after prev = Some(node)    list(prev,a :: done) ∗ list(head,rest)
```

Here `v` is the old link in `prev`. The last line follows by folding
one cell into a list. The program has changed a link. No theorem about
concatenation could have changed that link on its own.

4. The displayed proof supplies the equality for the new witnesses.
   The strict decrease is `length(rest) < length(a :: rest)`.
5. Failure of `head.take()` means the incoming head was empty. Hence
   `todo = []`, and `list(head,[])` contributes no node. The exit proof
   gives the required sequence for the chain at `prev`.

A reader who needs to debug the second assignment should be able to see
the affected row without rewriting the proof to name every field.

## Changes that distinguish the obligations

* Replace `node.next = prev` by `node.next = None`. The equations still
  hold. From the second iteration onward the old prefix cannot be
  folded into the new chain. With two equal payloads, distinct node
  identities still show exactly which node was lost.
* Use `length(done) + length(todo)` as the measure. Every ownership
  assertion and equality still holds, but the measure is constant.
* Return `head`. Even a one-node input leaves the entire answer in
  `prev`. Checking the back edge alone would miss this error.
