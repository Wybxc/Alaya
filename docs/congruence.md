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
require two reasons, even if they are identical.

## Giving a reason its expected equality

Consider a quantified assumption `step: fn(i: A) -> proof!(g(i) == h(i))`.
To prove `f(g(i)) == f(h(i))` the author can supply `Eq::lift(step(i))`
or `Eq::lift(step())`. The outer functions are unchanged. The selected
assumption fits at the single change from `g(i)` to `h(i)`. Its argument
is determined by those terms. This still works when `i` is bound by a
proof closure. See the [compiled examples](../crates/proof/tests/fixtures/placement.rs).

For `ab: proof!(a == b)` and goal `f(a, a) == f(b, b)` the order matters.

| Written expression | How positions are determined |
| --- | --- |
| `Eq::lift(ab, { ab })` | The first reason fixes the first argument. The block checks against the second equality. |
| `Eq::lift(ab, auto())` | The same position is fixed. Its proof remains open. |
| `Eq::lift(auto(), ab)` | Ambiguous. The first reason could cover `f(a) == f(b)` or `a == b`. |
| `Eq::lift(hole(a == b), ab)` | The explicit type fixes the first argument and asks for that proof. |

A reason with an independently inferred equality has priority at the
first exact match. For the others, the [placement pass](../crates/proof/src/evidence/parse/placement.rs)
aligns the ordered reasons with the given application tree. At a change,
it may either assign the next reason to the whole change, or descend
through function and argument. A candidate site needs a common type.
An application lacking mathematical arguments must type-match there
using the usual selected head. A block or hole without a known type
imposes no further constraint. No proof is attempted to choose between
positions, even if only one would be provable. Only one complete layout
is accepted. Supply a typed binding, explicit mathematical arguments or
a typed hole to disambiguate.

The pass records zero, one or multiple paths per number of consumed
operands. It retains the assigned types only on a unique path. After
selection, the ordinary reader above sees fully typed reasons and still
checks every source expression at its assigned position. The existing
all-explicit path remains available.

[Placement](../Svr/Proof/Placement.lean) describes this problem on
expanded Alaya terms, parameterized by a fixed compatibility test and
rigidity flag. `choices_iff` gives exact correspondence between the
reference enumeration and legal complete placements.
[PlacementComplete](../Svr/Proof/PlacementComplete.lean) proves that no
tree occurs twice, even for identical payloads. The three classifications
are exact. Empty input is rejected, as is any list with no valid layout.

[Frontier](../Svr/Proof/Frontier.lean) models the compressed loop. For
any fixed prefix, `align_single` relates every intermediate entry to the
enumeration. Matching rigid reasons stop descent at their positions.
An exhausted slot can still propagate through unchanged terms, but
cannot explain a change. `result_eq` identifies the last slot with the
classification of **complete** layouts. Hence `unique_iff` holds both
ways, and `ambiguous_iff` requires distinct legal placements.
`recovered` preserves all payloads in order and reconstructs the
congruence tree. `Frontier.denote` needs a proof of every assigned
equality, including any holes.

These are kernel theorems about expanded terms, a fixed test and an
extensional table indexed by natural numbers. Rust uses a sparse map,
looks up types, expands abbreviations and short-circuits the
independently typed case. Correspondence of these operations with the
Lean inputs and implementation remains an experimental boundary.

[PlacementOracle](../scripts/PlacementOracle.lean) produces 250 small
probes from the uncompressed enumeration. Every list includes a request
for an expected type. [The test](../scripts/placement.py) compares
Rust rejection reasons for 216 impossible and 20 ambiguous placements.
For each of the other 14 cases it checks the actual assigned pairs
and operand order, plans the proof separately and compares all open
goals. Each of those programs still fails without evidence. These
probes use a curried binary function over a single abstract type.
The separate closed examples exercise actual replay.

## When two formulations really give the same checks

The [filter comparison](../corpus/decision/README.md) removes seven
argument lists while keeping the decisions, equations and reasons in
place. The source programs differ at index 4, the fifth obligation. The long version names the two local lists in
`Bool::cases_true(with_x, rest)`. The shorter version expands their
definitions during matching.

[DecisionBook](../DecisionBook.lean) installs both programs. Its
`accounts` theorem relates both to the same declaration, registry and
root claim. `different` proves that a written expression really changed.
`agreement` proves that all 17 source jobs share the same interface and
the same list of fixed derivations. [Agreement.same_checker](../Svr/Proof/Agreement.lean)
gives equality of the corresponding Alaya validation actions for any
output name and any such pair of jobs. This compares leaf validations.
Each program still needs its own correspondence proof. The [integration
test](../scripts/decision.py) additionally checks byte equality of the
emitted job files, including assembly.

## Evidence and scope

Each occurrence takes the next supplied expression with its orientation.
The ordinary checker still verifies each of its premises. A type probe
cannot create a theorem. An untyped hole requires a unique location.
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
