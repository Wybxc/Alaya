# What a successful check guarantees

Begin with the claim you need to establish. A type check, a proof about the
input, and a proof about a source program are different claims.

## I received a term from another program

The [checker](../Alaya/Typing/Checker.lean) accepts raw syntax under a
signature, type parameter count and variable context. A successful result
contains an inferred type, a term with exactly that type and scope, and
a proof that erasing it returns the supplied syntax.

[Completeness](../Alaya/Typing/Completeness.lean) gives the converse for
terms that already have a type. If type constructor IDs and constant IDs
are unique within their respective tables, erasing a typed term and checking
it at its original type succeeds.

This boundary starts at the supplied `Raw` value. To draw conclusions about
source text or a program in another language, establish that the front end
produced the intended input.

## I transformed a term

| Operation | Guarantee | Source |
| --- | --- | --- |
| Rename or substitute | Denotation agrees under the corresponding environment change. | [Substitution](../Alaya/Semantics/Substitution.lean) |
| Drop the innermost variable | If strengthening succeeds, weakening the result recovers the original term. | [Strengthening](../Alaya/Transform/Strengthen.lean) |
| Match a pattern | The solutions reconstruct the input and have their declared types. | [Matching](../Alaya/Transform/Pattern.lean) |
| Reduce a term | Each β-step and every budgeted result preserve denotation. Some finite budget reaches normal form. | [Reduction proofs](../Alaya/Transform/Soundness.lean) |
| Extend a signature | An embedding preserves erasure. Compatible interpretations preserve denotation. | [Embedding](../Alaya/Module/Embedding.lean) and [linking](../Alaya/Module/Linking.lean) |
| Expand a named function | The implementation checks the expanded term at the original type. The general semantic preservation theorem uses `sorry`. | [Unfolding](../Alaya/Spec/Unfold.lean) |

The normalization result concerns β-reduction. A registered function is
a constant to that reducer. A [definition by equations](functions.md)
uses a library-provided eliminator. Checking the generated term cannot
establish that an arbitrary eliminator implements the intended recursion
equations. Supply or prove those laws separately.

## A client sent me a proof

Fix the target independently of the proposal and choose the allowed facts.
A successful [replay](../Alaya/Proof/Replay.lean) produces
[`Evidence I target`](../Alaya/Proof/Evidence.lean). In mathematical terms
it supplies a closed, typed proposition `p` together with both
`p.erase = target` and a proof of `closed I p`.

This rules out substituting a proof of a different proposition. It does
not select the interpretation for you. A symbol called “addition” could
be bound to multiplication at the same type. Fix the intended interpretation
and use a [correspondence proof](reflection.md) when connecting a term to
a native definition.

## Which assumptions remain?

Lean checks proof terms relative to the declarations and axioms they use.
A proof inherits the assumptions of its dependencies, including any
admitted proof supplied by a library. You can inspect a particular result
directly in Lean.

```lean
import Alaya

#print axioms Alaya.checker_complete
#print axioms Alaya.normalize_sound
#print axioms Alaya.Library.unfoldCall_sound
```

The last command reports `sorryAx`. It marks an outstanding proof obligation.
A successful `lake test` is a build and behavior check. It does not exclude
admitted proofs. Likewise, a successful runtime check observed by another
program does not establish a theorem about that program's execution.
