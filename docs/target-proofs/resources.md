# What can be used twice?

Let `P`, `Q`, `R` and `S` be arbitrary assertions in a commutative BI
logic. `P ⊢ Q` means that any resource satisfying `P` satisfies `Q`.
`P ∗ R` describes separately held parts. `emp` is the unit for `∗`.
Assume no general right to discard or duplicate an assertion.

## Keep an unrelated assertion

```text
wand_frame
    P ∗ (P −∗ Q) ∗ R ⊢ Q ∗ R

    assume (source, convert, spare)
    let result = apply(convert, source)
    show Q ∗ R by (result, spare)
```

`convert` is an occurrence of a separating implication. The step uses
both that occurrence and `source`. The universal part of the reasoning
is wand elimination, `(P −∗ Q) ∗ P ⊢ Q`. Monotonicity of `∗` carries
`spare` through this step. All the reader needs to see about `spare`
is where it came from and where it ends up.

## Reuse the rule on two inputs

```text
map_both(step : proof of P ⊢ Q)
    P ∗ P ⊢ Q ∗ Q

    assume (left, right)
    let first  = apply(step, left)
    let second = apply(step, right)
    show Q ∗ Q by (first, second)
```

Here `step` is evidence of a theorem. It can justify both lines.
The two inputs satisfy the same assertion, yet the proof needs them
both. An alternative statement with just one input needs a further
hypothesis.

```text
map_twice(step : proof of P ⊢ Q, duplicate : proof of P ⊢ P ∗ P)
    P ⊢ Q ∗ Q

    assume one
    let pair = apply(duplicate, one)
    show Q ∗ Q by apply(map_both(step), pair)
```

**Try a change.** Use `left` twice in `map_both`. Take `P = Q` to
mean “owns exactly one cell” and let `step` be the identity rule. A
two-cell heap supplies two such occurrences. The first use accounts
for one cell. Reusing it fails to supply a disjoint second cell. The goal remains provable from the
original inputs. A checker should distinguish an invalid argument from
a false conclusion.

**Try another change.** Drop `duplicate`. One cell suffices for `P`
and cannot satisfy `P ∗ P`. Similarly, dropping `spare` from the
conclusion of `wand_frame` would in general require a reason to dispose
of `R`. A proof of `R ⊢ emp` would suffice.

## Share an assumption across alternative proofs

```text
merge(on_left  : proof of P ∗ R ⊢ S,
      on_right : proof of Q ∗ R ⊢ S)
    (P ∨ Q) ∗ R ⊢ S

    assume (choice, common)
    match choice
        left p  => show S by apply(on_left,  p, common)
        right q => show S by apply(on_right, q, common)
```

Both branches must justify `S`. Each gets the incoming `common`. The
proof appeals to distribution of separation over disjunction and
disjunction elimination. There is no runtime inspection of a tag.

**Try a change.** With inputs `P ∗ Q ∗ R`, try to prove `S ∗ S` by
putting both branch bodies in a pair. Take `P = Q = emp` and `R = S`
an exclusive cell. Both supplied rules hold, but one cell cannot fill
the two outputs. A global count of variable names would also reject
the valid proof above. What matters is how the subproofs combine.
