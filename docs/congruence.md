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
