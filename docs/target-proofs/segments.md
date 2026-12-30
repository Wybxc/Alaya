# Joining a list and keeping the right to rebuild it

A caller owns a chain, wants to work on the suffix, and will eventually
need the whole chain back. Can the proof explain where the cut lies, why
the prefix survives, and which suffix can be returned?

The [downstream proof](../../examples/proof-mode/examples/segments.rs)
now checks all three arguments through `cargo alaya`. It moves each input
pattern into a match arm and states the input split explicitly. The BI
and the single-cell assertion are both parameters. The concrete heap
below gives one interpretation.

## What a segment owns

Use finite heaps with disjoint union. `cell(x,a,n)` owns exactly one node
at the non-null address `x`, with item `a` and next link `n`. The endpoint
of a segment needs no ownership of its own. `⟦φ⟧` holds on the empty heap
precisely when the mathematical statement `φ` is true.

```text
seg(x,y,[])       = ⟦x = y⟧
seg(x,y,a :: xs)  = ∃ n. cell(x,a,n) ∗ seg(n,y,xs)
list(x,xs)        = seg(x,null,xs)
```

Here `∗` separates disjoint pieces of the heap. In particular an empty
segment supplies an equality and has no leftover storage. The endpoint
alone does not tell us whether the segment is empty. A one-node cycle
can satisfy `seg(x,x,[a])`.

## Join two segments

The tail of the first segment starts somewhere new. Induct on the items,
keeping the start address general so the induction hypothesis works at
that new address.

```text
join(x, y, z, xs, ys)
    seg(x,y,xs) ∗ seg(y,z,ys) ⊢ seg(x,z,xs ++ ys)

    assume (left, right)
    match xs
        [] =>
            let same = empty_segment(left)                 // x = y
            show seg(x,z,ys) by rewriting right along same

        a :: tail =>
            let (next, first, rest) = open left
            let ih = join(next, y, z, tail, ys)
            let suffix = apply(ih, rest, right)
            show seg(x,z,a :: (tail ++ ys))
                with witness next and (first, suffix)
```

The recursive call specializes a theorem. Its application uses two
particular pieces of this heap. The first cell stays available for the
last line. No memory instruction ran, even in the empty case where
`right` changed its description.

**Try a change.** Keep the induction hypothesis fixed at `x`. A first
cell at `x` pointing to a different address already defeats that proof.
The useful diagnostic names the needed start `next` and the available
start `x`. The statement itself remains true.

## Find the cut

In the other direction the caller knows the two lists of items but
has no name for the boundary address.

```text
cut_at(x, z, xs, ys)
    seg(x,z,xs ++ ys) ⊢ ∃ m. seg(x,m,xs) ∗ seg(m,z,ys)

    assume whole
    match xs
        [] =>
            show the split with witness x and (empty at x, whole)

        a :: tail =>
            let (next, first, rest) = open whole
            let (m, prefix, suffix) = open apply(cut_at(next, z, tail, ys), rest)
            let longer : seg(x,m,a :: tail) =
                with witness next and (first, prefix)
            show the split with witness m and (longer, suffix)
```

`m` can appear in the local proof of `longer` and under the existential
in the result. Opening this assertion grants no executable way to
obtain a pointer. Computing the cut in a program would require traversal
or another source of the address.

**Try a change.** Choose `z` for the witness on every input. With an
empty prefix and a one-node list, the cut must be the first node.
The wrong witness demands that this node equal `null`.

## Keep a way back

A client may eventually return a *different* sequence of items. Package
the prefix with a proof that will accept any disjoint replacement suffix
with the same endpoints. `−∗` is separating implication.

```text
focus(x, z, xs, ys)
    seg(x,z,xs ++ ys) ⊢
        ∃ m. seg(m,z,ys) ∗ (∀ ws. seg(m,z,ws) −∗ seg(x,z,xs ++ ws))

    assume whole
    let (m, prefix, suffix) = open apply(cut_at(x, z, xs, ys), whole)
    let rebuild = proof
        for arbitrary ws
        given replacement : seg(m,z,ws)
        show seg(x,z,xs ++ ws)
            by apply(join(x, m, z, xs, ws), prefix, replacement)

    show the result with witness m and (suffix, rebuild)
```

Take a chain with items `[a,b,c]` and cut after `[a]`. If a program
returns the suffix with items `[d,c]` at the same address, the client
can recover `[a,d,c]`. This theorem supplies the reassembly argument.
The program still owes a proof of the change from `b` to `d`.

**Try a change.** Return `prefix` alongside `suffix` and `rebuild`.
On a heap with a nonempty prefix, the wand needs those very cells to
produce the combined chain. Quantifying over `ws` gives a choice of
what to return, with no right to rebuild twice.
