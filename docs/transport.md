# Putting the reason next to the comparison

The [five proofs of the filter bound](../corpus/transport/README.md)
all use induction on the list and cases on the predicate at the head.
Compare just the end of the inclusion case, once `size` and `total`
have identified the two lengths.

```rust
transport(Eq::lift(size, total), Nat::succ_le_succ(ih))
```

```rust
calc! {
    length(filter(keep, xs)) == succ(length(rest)) => size;
    _ <= succ(length(tail)) => Nat::succ_le_succ(ih);
    _ == length(xs) => Eq::symm(total);
}
```

The first form is compact if the reader has both types in mind. In the
second the only inequality is the induction step. In the other branch
the left side is `length(rest)` and the reason is `Nat::le_step(ih)`.
For this problem I prefer [one continuous calculation](../corpus/transport/chain.rs)
including the computation of the filtered length. A separate chain and
name for a size used once repeats the endpoints and separates the
comparison from the test. A separate claim pays off when used twice.
This is a judgment about these sources, with no claim about reader studies.

## What a join consumes

Read each row as a proposition with evidence in its own lexical context.
The left fold retains the relation head **and its type arguments**. In
particular, `Eq<Nat>` and `Nat.le` have different type argument lists.
The first endpoint of each row must be the previous endpoint. Given
evidence for the two rows below, the planner emits ordinary Alaya steps.

| Accumulated | Next | Result | Assembly |
| --- | --- | --- | --- |
| `x = y` | `R y z` | `R x z` | Use congruence twice to prove `R x z = R y z`, then transport the second proof. |
| `R x y` | `y = z` | `R x z` | Use symmetry and congruence to prove `R x z = R x y`, then transport the first proof. |

Here `R` is a binary predicate other than equality. Transport is an
existing inference of the checker. It does not request an order theorem
or select evidence. An additional table entry for either pair is
ambiguous and fails before permission checks. Equality followed by
equality still needs the authorized `Eq.trans` registration. Other
ordered joins use the [registered theorem](signatures.md) as before.
We never reassociate the chain to avoid an unavailable dependency.

A Rust calculation expression infers its result from the selected
heads. The independent Lean planner checks the actual endpoints, row
proofs and final type. Intent re-reads the ordered rows with the fixed
registry and scope. The assembly and each mandatory job must validate.
The same construction works on propositions with `Or` in place of
an order relation.

## Proven and exercised

* [TypedRows](../Svr/Proof/TypedRows.lean) characterizes the accepted
  nonempty path. `Continue.replace` preserves the surrounding path
  given the same incoming and outgoing operators and endpoints.
  [Rows](../Svr/Proof/Rows.lean) relates the uniform fragment to it.
* In [Transport](../Svr/Proof/Transport.lean), `permitted_iff` gives
  exactly the three alternatives. `compose` works for an endpoint
  interpretation into a common type, interpreted equality implying
  equality of values, valid registered compositions and proven edges.
  This abstract theorem does not prove the Rust implementation or
  grant validity to arbitrary registered theorems.
* [CalculationBook.filter_length_le](../CalculationBook.lean) installs
  the frozen continuous proof and its accounting checks. The kernel
  [negative controls](../Svr/Proof/AccountTest.lean) reuse a true
  theorem with the original answers under conflicting registrations
  or malformed equality arity. All must fail.
* `lake env python3 scripts/styles.py transport` compares the five
  programs against the same public law, checks the exact frozen input,
  checks public dependencies and counts the private jobs. Replacing
  one supplied premise of symmetry with `auto()` narrows that job to
  `total`. The other 17 stay identical. The assembly is rebuilt.
  [One edit](../BranchBook.lean) changes the final six obligations into
  eight. [Local replacement](composition.md#replacing-a-branch) describes
  the exact interval proved in Lean.
  `lake env python3 scripts/calculations.py` tests both directions,
  a shortcut proving the whole goal alongside bad rows, permissions
  and the independent rejection of missing or ambiguous joins.

The staged Rust parser, name resolution and profile projection are
tested at this boundary. The formal text round trip for canonical
`by_contract!` proofs does not cover arbitrary `calc!` source.
