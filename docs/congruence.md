# Lifting supplied equalities through a displayed expression

The eye should be able to follow the change and see the reasons beside
it. In the multiplication branch of substitution, we already display the
two endpoints. Writing the unchanged function and the reflexivity steps
again distracts from the induction hypotheses.

```rust
_ == eval(x, mapped) * eval(y, mapped)
    => Eq::congr(Eq::congr(Eq::refl(Int::mul), left), right);
```

The experiment keeps the orientation and order of the two hypotheses.

```rust
_ == eval(x, mapped) * eval(y, mapped) => Eq::lift(left, right);
```

## Reading rule

Start from a fixed equality. Walk the two displayed terms together,
left to right in application order.

1. If the terms agree, supply reflexivity and consume no reason.
2. If the next reason has this pair of endpoints in this direction,
   consume that reason exactly once.
3. Otherwise, for applications on both sides, apply congruence to
   the two functions and then to the two arguments.
4. Reject an unexplained change, remaining reason or missing type.

Only lexical abbreviations and the structural scrutinee definitions are
transparent here. A branch equation, an abstract witness and an ordinary
hypothesis have no definitional value. There is no implicit symmetry,
transitivity, descent under a binder or search. Two changed occurrences
require two reasons, even if they are identical. A proof with no inferred
type needs a typed local binding or the existing explicit constructors.
The fully explicit spelling remains the scope and evidence control.

## Evidence and scope

Each occurrence takes the next supplied expression with its orientation.
The ordinary checker still verifies each of its premises. A type probe
cannot create a theorem. An untyped hole has no location to match.
A typed hole such as `hole(a == b)` opens exactly that equality and
remains an error under `--no-search`. A name under an intervening binder
uses the existing lexical weakening rules. No permission is added for
reflexivity or congruence. Both already have primitive Alaya instructions.

[Congruence.exact_inputs](../Svr/Proof/Congruence.lean) concerns the
deterministic walk on Alaya terms after lexical slots are expanded.
On success it gives both original endpoints, a nonempty input and the
complete ordered list of reasons, including their evidence payloads.
`Tree.transfer` constructs a term at the same type and in the same
context. With unique type and constant IDs, `denote_eq` gives equality
of the original typed denotations under any interpretation and assignment
where all supplied equalities hold. This proof uses Alaya erasure,
typechecking completeness and injectivity. No Rust proof expression is
a hypothesis of the kernel by itself.

The proof does not cover parsing, Rust type synthesis, lazy unfolding of
mathematical lets or emission of a flat DAG. In [the corpus comparison](../corpus/congruence/README.md),
we change 28 sites in five functions. [The test](../scripts/lifting.py)
removes location fields and consistently renames local block IDs based on
those positions. It compares the complete plans, including all claims,
permissions, assigned evidence, local contexts and assembly instructions,
then replays both new modules in fresh processes without search.

## Using a proved judgment

At an abstraction in the [preservation proof](../crates/examples/src/transport.rs),
the reader needs to see why the term has its original type. Induction
provides the body in an extended context. Rebuilding it proves a judgment
about a particular abstraction at a particular arrow type.

```rust
let ih: proof!(typed(cons(a, ctx), next, b)) = preservation(hbody, inner);
let lam: proof!(typed(ctx, abs(a, next), arr(a, b))) = Typing::abstract_term(ih);
transport(Eq::lift(shape, arrow), lam)
```

The goal is `typed(ctx, out, ty)`. The premise named `shape` proves
`out == abs(a, next)`, and `arrow` proves `ty == arr(a, b)`. They justify
the two changes from the required proposition to the known proposition.
`transport` takes an equality of propositions in this direction and a
proof of the right side. Its result is a proof of the left side.

In the beta case the known judgment contains `f`, while the required
one contains its abstraction. Here `redex` goes from `f` to the
abstraction, so the author supplies `Eq::symm(redex)`. When both
directions are possible, no attempt is made to pick a more convenient
one. A wrong proof that happens to synthesize the right endpoint types
is still checked internally.

`Congruence.transport` starts from a successful comparison, the oriented
premises and a typed proof obligation on the right that holds at the
given interpretation and environment. It reconstructs a typed proposition
with the exact left erasure and proves that it holds there as well.
`Tree.swap_spec` justifies the reverse traversal used in the metaproof.
It swaps the two endpoints of each reason without reordering reasons or
changing their payload. The same signature uniqueness conditions apply.

[TransportBook](../TransportBook.lean) installs the Rust proof with the
registered `Typing.cast_term`, `Typing.cast_type` and `Eq.trans` rules
removed. [DependencyAudit](../Svr/DependencyAudit.lean) walks Lean
declarations referenced from the types and values of the two theorems,
including indirectly called helpers. The [audit](../scripts/CheckAxioms.lean)
requires both cast declarations in the earlier preservation proof and
excludes them in this one. It checks the substitution dependency in both.
This is an executable check of the declarations visible to Lean, separate
from the standard transitive axiom audit and from the transport theorem.
