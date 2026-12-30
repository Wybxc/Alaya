# Change the logic and try the proofs again

Suppose a downstream library wants to keep the way authors name a
lemma, give a local argument and state a conclusion. How much of the
reasoning in [the BI proofs](resources.md) can it keep? These two
small interpretations specify their own rules.

## An ordered trace

A trace is a finite word. An assertion is a set of words. Entailment
is inclusion. `A · B` consists of a word from `A` followed by a word
from `B`. The unit contains only the empty word. A literal such as
`"["` stands for its singleton language.

A decoder accepts a payload in language `P` and certifies it belongs
to `Q`. The framing characters must stay in order.

```text
envelope(step : proof of P ⊢ Q)
    "[" · P · "]" ⊢ "[" · Q · "]"

    assume (opening, payload, closing) in order
    let classified = apply(step, payload)
    show "[" · Q · "]" by (opening, classified, closing)
```

To check the whole argument, take any input word. By the premise it
has a decomposition `"[" ++ text ++ "]"` with `text ∈ P`. The rule gives
`text ∈ Q`. The same decomposition witnesses the result. Concatenation
is monotone in its middle argument. Neither delimiter moved.

**Try a change.** Put `closing` first. With `P = Q = {"a"}` the word
`[a]` cannot witness membership in the requested reordered language
`{"]a["}`. Using each name once is insufficient.

A stronger test selects two pieces separated by an untouched delimiter.
Take `P = {"a"}`, `D = {"-"}` and `T = {"b"}`. A rule for `P · T` can
classify `ab`. Applying it to the outside pieces of `a-b` and returning
the dash at the end would silently assume `a-b = ab-`. The only allowed
regroupings here preserve order and adjacency.

## Evidence that two results are possible

Now use sets of reachable results. For this problem the input is a
single natural number and a command returns a finite **set** of natural
numbers.
Choice takes union. Sequencing applies the next command to every result
and takes the union. An assertion `exact(k)` means that the entire result
set equals `{k}`. A set satisfies `A ⊕ B` if it is the union of two sets
satisfying `A` and `B`. Overlap is allowed.

```text
sample(n)
    let v = choose(n, n + 1)
    return 2 * v

both_results(n)
    outcomes of sample(n) satisfy exact(2*n) ⊕ exact(2*n + 2)

    let lower = the image of {n}     under doubling
    let upper = the image of {n + 1} under doubling
    show lower = {2*n}                   by computation
    show upper = {2*n + 2}               by distributivity
    show outcomes = lower ∪ upper        by image of a union
    conclude with the two witnesses lower and upper
```

This proof gives a run for each advertised result and accounts for
all runs. Merely checking that each run returns an allowed number
would establish only inclusion.

**Try a change.** Replace the choice with `n`. Every returned value
still satisfies `result = 2*n ∨ result = 2*n + 2` after doubling, but no witness
for the upper singleton exists. In contrast, `choose(n,n)` really does
establish `exact(n) ⊕ exact(n)` before doubling. The two parts can be
the same singleton. Interpreting the pair as disjoint ownership would
reject that valid proof.

## Change the evidence, keep the observation

Suppose either of two licenses allows a classifier to run. In the first
case the first license justifies the change from `P` to `Q`. In the
second, the other license justifies it. The incoming word is available
in both arguments. In neither case may the argument swap the delimiters.

```text
classify_under_either(word, framed, license)
    case license of
        first(a)  => classify the middle of framed by the rule for a
        second(b) => classify the middle of framed by the rule for b
```

Check three independent changes. Passing the wrong license in one branch
must fail. Giving the classifier the whole word instead of the middle must
also fail. Reusing the same decomposition in both alternatives is valid.
A global count of variable references cannot distinguish these cases.

For outcomes, now let the two results coincide. A singleton covers itself
twice. This follows from the definition of union and holds for every set
of outcomes. To prove an arbitrary claim about both parts, use the original
set twice as a witness and the original evidence twice for that claim.
Neither step licenses contraction of an arbitrary spatial occurrence.

## What survived

The argument still has local names, an application of a proved rule,
a visible intermediate result and a conclusion from named evidence.
The trace proof needs a contiguous portion in an ordered context.
The outcome proof can use overlapping witnesses. A rule for permuting
or splitting a BI context would give the wrong answer in at least one
of these settings.
