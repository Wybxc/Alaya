# What the proofs ask of the language

The [collection](README.md) starts from arguments that should make
sense on the page. This comparison considers possible explanations
after reading them. It leaves open whether a feature lives in the
language, an elaborator, a proof library or a program verifier.

## Which details matter to the reader?

In [`join`](segments.md#join-two-segments) the author chose the induction
variable, the instance of the induction hypothesis and the witness for
the first link. Losing any of those choices makes the step harder to
follow. Inserting a permutation, a frame and two reassociations would
make it harder to find them.

The short version should admit a local expansion. For example, the
single line `let suffix = apply(ih, rest, right)` can be explained
entirely at its use site.

```text
ih at next     seg(next,y,tail) ∗ seg(y,z,ys) ⊢ seg(next,z,tail ++ ys)
inputs         rest and right
kept           first : cell(x,a,next)
conclusion     first : cell(x,a,next), suffix : seg(next,z,tail ++ ys)
reason         apply the induction hypothesis under separation with first
```

This expansion is a check on readability. A proof should remain clear
when it is hidden. A reader investigating an error should be able to
recover the instance, the justification and the affected names.

## Compare the apparent common operations

| What the author writes | Similar uses | What a justification must distinguish |
| --- | --- | --- |
| Name a result | `ih` in `join`, `suffix` in `join`, `a` in `twice` | A proof of a theorem, one occurrence in an entailment, and a runtime value with a postcondition |
| Apply a rule | `trans`, `apply(step, left)`, `apply(convert, source)` | Equality composition, reuse of an entailment, and use of an owned wand |
| Give a pair | `wand_frame`, `envelope`, `both_results` | Disjoint composition, ordered concatenation, and union with possible overlap |
| Give cases | `append_assoc`, `merge`, `try_take` | Data induction with smaller arguments, logical elimination covering both proofs, and control flow constrained by an atomic observation |
| Introduce a local name | `next` in `join`, `w` in `reborrow`, `b` in `twice` | An existential witness, a universally chosen index, and every permitted return of a specific call |
| Use a fact to finish | `move_one`, `join`, `reverse` | Computation or equality transport, rewriting an assertion's description, and proving facts about a state reached by execution |

The table suggests sharing ways of **presenting** arguments. Each row
also gives a reason to preserve the particular judgment being proved.
For example, a proof of `Advance(f,C)` can justify a call at a matching
site. It cannot perform the call or turn an assertion about an old
counter into one about a new counter by itself.

## What changed on a second reading?

### Let the surrounding proof explain which names can be used

Counting occurrences looked sufficient in `wand_frame`. It rejects
[`merge`](resources.md#share-an-assumption-across-alternative-proofs),
where both alternatives use `common`, and accepts a swapped
[ordered trace](other-logics.md#an-ordered-trace). Requiring every pair
to use disjoint inputs then rejects the equal singleton witnesses in
[`choose(n,n)`](other-logics.md#evidence-that-two-results-are-possible).

A design needs to explain which premises a subargument may use and
how its conclusion participates in the enclosing proof. Test this
with the three examples together before selecting a context representation.

### Leave an unchanged part implicit when its preservation follows

[`wand_frame`](resources.md#keep-an-unrelated-assertion) uses
monotonicity of separation. [`twice`](calls.md) needs the frame property
of a program specification and a continuation valid for every permitted
answer. [`twice_at`](indexed.md) additionally has to connect the actual
borrowed place to the spatial premise. Matching an assertion by its
current integer value gives the wrong result on two equal counters.

The common author experience is that an untouched part needs no
repeated instruction. A useful explanation of preservation identifies
the rule and the actual part it keeps.

### Give scope a precise end condition

The witness in [`cut_at`](segments.md#find-the-cut) ends up under an
existential. A [child loan](restoration.md) needs a permission and the
current field. An [open invariant](once.md#transfer-at-a-single-atomic-step)
requires its assertion and the restored right to open it, on success
and failure. Local scope can delimit all three arguments. Each ending
still needs its own evidence.

### Make assisted proofs accountable to the statement

[`move_one`](lists.md#explain-one-iteration-in-two-ways) states exactly
which equality and which lemma are in play. Swapping its direct and
assisted proofs should leave every client unchanged. A strategy may find
an intermediate equality or rearrange a product. It must justify the
requested claim under the permitted premises, including local claims
that the final result happens not to use.

## How much should a caller write?

Compare three accounts of the positive branch of
[`twice_at`](indexed.md#check-a-plausible-mistake) with input `[4,4]`.

* **Just the arithmetic.** The index is in range, the count is bounded
  by two and the total increases by that count. The wrong-position
  variant satisfies all three facts.
* **Every resource.** Expanding the branch shows the slot, the node,
  the first field, the recursive call's input and its returned chain.
  The first differing assertion becomes visible, but the unchanged
  allocation details obscure the reason for preserving that field.
* **The relation the caller needs.** Keep the local fact that the head
  count `h` is unchanged. For any return `r`, name the returned tail
  `tail ++ ((n + value(r)) :: post)` and show that prepending `h`
  gives the promised list. Expand the place and frame only on demand.

In the caller's proof, let `q` name the next address obtained by opening
the nonempty chain before the call. The local argument can now refer
to that witness after the call.

```text
let r = twice_at(&mut node.next, k - 1, f)
proof {
    let updated = tail ++ ((n + value(r)) :: post)
    show Chain(x.next,q,updated) by the recursive contract
    show Chain(s,x,h :: updated) using the unchanged head and this tail
    show h :: updated = pre ++ ((n + value(r)) :: post) by pre = h :: tail
}
return r
```

The third account separates the valid call from the failing return
without enumerating every slot. In particular a diagnostic that
rejects the wrong-position call solely because the field had value `4`
would confuse the precondition with the client's obligation. This is
a reason to try a result-dependent local claim before adding a new
command for selecting fields.

## Check a design against two representations and two logics

* **A name introduced by a pattern.** Opening a nonempty segment binds
  an arbitrary next address and two assertion occurrences. Reuse the
  address in several formulas. Returning a cell twice needs a proof
  of contraction for that assertion. Letting the address escape needs
  a result which binds it. A rule based on counting variable mentions
  would miss both distinctions.
* **A link stored in a slice.** In the [indexed version](reverse.md#change-the-representation)
  the verifier can infer the address calculation from the program.
  The author knows why the next index denotes the remaining list. A
  single rule can expose the current link and promise to rebuild the
  invariant given the replacement link. Trying the same rule after
  deleting the store reveals the missing premise.
* **An abstract replacement.** The [three-call client](calls.md#change-the-operation-and-the-frame)
  uses the results in later calls. Inferring which index instantiates a
  contract and proving that the required resources are present are
  separate questions. Strengthening a provider's promises should
  preserve the client's proof.
* **Order and overlap.** A split of a word has a left and a right
  boundary. A union of sets can use an outcome in both witnesses.
  Both arguments can use a named rule, alternatives and local proofs.
  Automatic rearrangement of a product requires an exchange theorem.
  Disjointness of two witnesses needs a premise in the relevant logic.

Try to explain each failed variation with the same evidence that supports
the successful one. A change of representation may demand a new access
rule. A change of logic may demand a new elimination rule. Neither should
change the meaning of a mathematical equality used in the argument.
