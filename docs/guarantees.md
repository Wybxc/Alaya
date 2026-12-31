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
| Expand a named function | If the original signature passes `validateIds`, each successful expansion preserves the call's type and denotation in every caller environment. | [Unfolding](../Alaya/Spec/Unfold.lean) |

The normalization result concerns β-reduction. A registered function is
a constant to that reducer. A [definition by equations](functions.md)
uses a library-provided eliminator. Checking the generated term cannot
establish that an arbitrary eliminator implements the intended recursion
equations. Supply or prove those laws separately.

The optional [conversion laws](../Alaya/Proof/Conversion.lean) start at a
successful `AtStep.infer`. Both `beta` and `convert` reuse a proof from the
same scope. The output and the old proposition have typed representatives
with exactly those erasures and equal denotations in every environment.
For conversion the signature must have unique type and constant names.
`convert_iff` specifies both directions of the operational test, including
the budget on **both** propositions. Equality of denotations alone does
not imply that the comparison succeeds. The result concerns these two
instructions, independently of kernel acceptance of the entire certificate.

Raw type comparisons use the structural equality decision procedure.
Lean's generated boolean comparison for the mutual type and argument
syntax had opaque partial helpers. [Comparison](../Alaya/Syntax/Comparison.lean)
provides optional `LawfulBEq` instances for the inspectable version.

## A client sent me a proof

Fix the target independently of the proposal and choose the allowed facts.
Alaya provides two interfaces for different kinds of evidence.

### A derivation with local scopes

[Proof.validate](../Alaya/Proof/Kernel/Validate.lean) checks a scoped
derivation against a verifier-supplied [claim](proofs.md). It builds a Lean
declaration of type `Alaya.Proof.Claim.holds lib claim` and checks the
declaration in a disposable kernel environment. This type mentions the
original claim, including its definitions and context. Each declared
function gets the meaning of its checked body. Variables are universally
quantified and assumptions become implications.

The kernel establishes the proposition relative to the selected library
and the assumptions of the resulting term. The verifier must supply the
intended library, its matching native name, the original goal and the
policy for acceptable evidence. A successful CLI response also relies on
the running checker, its decoding of the two files and its reporting.
[Installing the declaration inside Lean](../tests/lean/AlayaTest/ModelReplay.lean)
allows further proofs to refer directly to the checked theorem.

The optional [instruction history](../Alaya/Proof/History.lean) relates
individual steps to this declaration. Given a successful run of
`Proof.validate`, `Acceptance.validated_history` recovers the actual
number of type parameters, root context, child extensions and checked
nodes. For each instruction `History.visit` gives the input frame and
prefix, the successful inference and proposition check, and the exact
output statement and Lean proof expression. `History.reference` connects
a successful same-scope lookup to the earlier instruction at that index.
The designated root node supplies the value closed over the claim, even
when further instructions follow it. The history is a theorem about the
existing compiler. It adds no field to a certificate or runtime log.

[The conversion example](../tests/lean/AlayaTest/History.lean) uses this interface
to prove that the conclusion agrees with a particular hypothesis under
every interpretation. Changing the cited node to a child assumption
makes validation impossible even if the same proposition occurs in
the root. A hypothesis about a successful `MetaM` run is distinct from a
process exit code. The example separately runs the validator, installs
the valid declaration and checks the failing instruction.

Keep three dependency questions separate.

1. Which rules may a producer reference? The checker enforces the
   claim's allowlist on every `fact` step. The policy is separate from
   the truth of the proposition.
2. Which rules occur on paths to the conclusion? The CLI reports this
   subset as `dependencies`. It can be smaller than the allowlist or
   the set of references anywhere in the file.
3. Which axioms do those Lean theorems use? Inspect the declarations
   themselves. A direct rule ID cannot answer this question.

A successful derivation does not establish that every source-level
assertion was submitted, that a particular search algorithm was used or
that a Rust program implements a mathematical function. See
[proof programs and obligations](obligations.md) for counterexamples.

### An exact fact reference

A successful [replay](../Alaya/Proof/Replay.lean) produces
[`Evidence I target`](../Alaya/Proof/Evidence.lean). In mathematical terms
it supplies a closed, typed proposition `p` together with both
`p.erase = target` and a proof of `closed I p`.

This rules out substituting a proof of a different proposition. It does
not select the interpretation for you. A symbol called “addition” could
be bound to multiplication at the same type. Fix the intended interpretation
and use a [correspondence proof](reflection.md) when connecting a term to
a native definition.

## I verified Rust with Cargo

The [correctness mode](programs/pure.md#correctness-modes) applies to the
decoded SVR graph under its entry conditions, including sufficient
stack space. Both modes require safe progress on every reachable finite
prefix and the declared postcondition on normal return. The [service
loop](../examples/proof-mode/examples/serve.rs) satisfies WP without
returning. Only TWP entails termination. A runner timeout alone settles
neither safety nor termination.

With [`#[alaya::may_unwind]`](programs/predicates.md#specify-both-exits)
the contract covers a second permitted exit after verified cleanup.
The final borrowed fields must satisfy the postcondition on either exit.
TWP requires termination and allows that exceptional exit. To guarantee
a normal return, exclude unwinding in the postcondition or omit the
attribute. Panic hooks, dynamic payloads and aborts are outside this rule.

The [mode selection](../Svr/Verification/Mode.lean) tries a total proof
before a default partial proof. The kernel checks the selected judgment.
A client assuming TWP cannot bind a provider whose checked guarantee is
only WP. Mathematical definitions and proof functions retain their own
logical termination requirements.

## Which assumptions remain?

Lean checks proof terms relative to the declarations and axioms they use.
A proof inherits the assumptions of its dependencies, including any
admitted proof supplied by a library. You can inspect a particular result
directly in Lean.

```lean
import Alaya
import Alaya.Proof.Conversion
import Alaya.Proof.History

#print axioms Alaya.Proof.Acceptance.validated_history
#print axioms Alaya.Proof.AtStep.convert_sound
#print axioms Alaya.checker_complete
#print axioms Alaya.normalize_sound
#print axioms Alaya.Library.unfoldCall_sound
```

Each theorem above uses only Lean's standard axioms of propositional
extensionality (`propext`), choice (`Classical.choice`) and quotient
soundness (`Quot.sound`). To check a result that uses your own library,
run `#print axioms` on that result as well. A successful runtime check
observed by another program does not establish a theorem about that
program's execution.
