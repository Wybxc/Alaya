# Hand a parcel to at most one thread

An invariant protects a Boolean flag and a parcel. A successful claimant
takes the parcel. A losing thread should obtain evidence that the flag
has been set. Which parts of this story are algebra, which require an
update, and which require an atomic instruction?

## A small ghost protocol

Use four elements for a ghost name `γ`. They are the unit `e`, a pending
state `p`, a receipt `r`, and a winner token `w`. Composition is partial,
commutative and associative. A dash marks an invalid pair.

```text
    ⋅   e   p   r   w
    e   e   p   r   w
    p   p   –   –   –
    r   r   –   r   w
    w   w   –   w   –
```

Write `Pending`, `Receipt` and `Win` for ownership of the three non-unit
elements at this same name. Use exact ownership for the algebraic
argument. Splitting and recombining follow the table. A permitted update
`a ⇝ b` must preserve validity with **every** compatible outside fragment.

```text
claim_update
    Pending ⇝ Win ∗ Receipt

    take any outside fragment f compatible with p
    then f = e                                      by the row for p
    show (w ⋅ r) ⋅ f is valid                        since w ⋅ r = w

share_receipt
    Receipt ⊢ Receipt ∗ Receipt
    show r = r ⋅ r                                  by the row for r

unique_winner
    Win ∗ Win ⊢ false
    show w ⋅ w is invalid                           by the row for w
```

The first line of reasoning licenses a ghost update where the surrounding
logic permits one. A heap or ghost world presently containing `p` does
not already contain `w`. The latter two proofs only describe a state.

**Try a change.** Reset `Receipt ⇝ Pending`. The compatible outside
fragment `r` survives a read of the receipt but is incompatible with `p`.
Looking only at the fragment being updated would miss the error.

## Transfer at a single atomic step

Assume a concurrent logic with a reusable handle to an invariant named
`N`. The handle permits access for one atomic operation when `N` is
enabled. While open, `N` cannot be opened again. Both outcomes must
restore the body and re-enable `N`. We assume this rule for the simple
state assertions below. A logic with extra guards must justify those
guards when instantiating the rule.

```text
Body = (flag ↦ false ∗ Pending ∗ Parcel)
     ∨ (flag ↦ true  ∗ Receipt)

Handle = invariant(N, Body)
```

Initialization supplies the false flag, the parcel and a fresh pending
token. With those resources the first alternative establishes the body.
Each participant gets a handle. `Parcel` is arbitrary and can itself be
exclusive. All participants refer to the same invariant and ghost name.

Use a strong atomic compare-and-set from `false` to `true`. It returns
`true` on success. On failure it observes `true` and leaves it unchanged.

```text
try_take(flag) -> bool
    given Handle
    ensures if result then Win ∗ Parcel else Receipt

    atomic compare_and_set(flag, false, true) returns won
        proof under N {
            case available(flag ↦ false, pending, parcel)
                won = true and flag ↦ true by the operation
                let (winner, receipt) = update pending by claim_update
                restore N using the second alternative (flag ↦ true, receipt)
                show Win ∗ Parcel by (winner, parcel)

            case taken(flag ↦ true, receipt)
                won = false and flag ↦ true by the operation
                let (inside, outside) = apply(share_receipt, receipt)
                restore N using the second alternative (flag ↦ true, inside)
                show Receipt by outside
        }
    return won
```

The operation gives the new physical flag, the update gives the winner
token, and the invariant supplies the parcel. Each step has a different
justification. On failure there is no permission to take a parcel.

## A client that never opens the invariant

```text
two_clients
    give the same Handle to two threads
    let (a,b) be the results of try_take in parallel
    keep each thread's promised resources at join
    show ¬(a ∧ b)
        assuming a and b, both postconditions supply Win
        their separated product contradicts unique_winner
```

The argument uses a parallel rule that returns the separating product
of the two postconditions. It preserves the joined resources alongside
the mathematical conclusion. It promises neither fairness nor that one
of these particular threads wins.

**Try a change.** Replace compare-and-set by an atomic load followed by
an atomic store. Two threads can both read `false` before either writes.
The invariant cannot stay open across the gap.

**Try another change.** Return from the failure branch before restoring
`N`. The visible result still equals `false`. The missing second
alternative and disabled invariant are independent outstanding obligations.
