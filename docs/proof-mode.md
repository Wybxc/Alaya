# An Iris-style proof mode for Alaya

**Design proposal.** The snippets illustrate a possible source language.
The current [inline syntax](programs/pure.md#prove-a-condition-at-a-statement)
checks mathematical goals. The [spatial interface](../Svr/Logic/Program/Spec.lean)
is already available to Lean clients.

## Start with the proof an author wants to write

A rule takes ownership of `P` to ownership of `Q`. A library author wants
to use it while preserving an arbitrary `R`. This should be an ordinary
reusable Alaya lemma, independent of MIR, addresses or loans.

```text
#[alaya::module]
pub mod resources {
    pub fn map_frame(
        p: IProp, q: IProp, r: IProp,
        step: proof!(entails(p, q)),
    ) -> proof!(entails(sep(p, r), sep(q, r))) {
        let (hp, hr) = intro();
        let hq = apply(step, hp);
        frame(hq, hr)
    }
}
```

`step` is a reusable proof of an entailment. `hp` names a spatial
hypothesis in one goal. The second line consumes `hp`. The resulting `hq`
can be used once unless a proof justifies reuse. The last line checks the
actual conclusion. Changing it to `frame(hq, hq)` must fail even when two
assertions have the same printed type.

An author proving a Rust function should still be able to write no script,
`proof! { auto() }` or a short local proof. A hole `proof! { _ }` should
show the current path, the accessible assertions and the exact goal.
A marker that needs only arithmetic should continue to show the familiar
pure context.

### Applying a program specification

Consider the point where a function must pass one field to `inc` and keep
its neighbor. A possible goal display is

```text
At the verified call to inc, in the branch n < 255

Pure          n : Int, bounded : 0 ≤ n < 255
Reusable      inc_spec : contract for the resolved inc slot
Spatial       cell : field(p, n)
              other : field(q, m)
              capacity : space(k)
To prove      the call precondition, with a continuation for every result
```

At the **call** the checker can offer a structured application. The author
selects `cell` and `capacity`. The rest of the context stays with the
continuation. On return it sees the callee's public postcondition including
the new field, the restored reservation and the unchanged `other`. The
caller must still establish its own goal. Where a borrow was opened, the
lender's restoration obligation must be met at the authorized point.

A possible spelling inside the proof language is

```text
proof! {
    let (ret, post) = apply_spec(inc_spec, (cell, capacity));
    let (fact, new_cell, restored) = destruct(post);
    auto()
}
```

`ret` is a fresh, universally quantified result in the continuation.
`post` is a new spatial hypothesis at that result. The input names refer
to occurrences in the selected goal. A
function's Rust body remains the only source of executable calls. Applying
a specification consumes a proof obligation for an identified call. It
cannot insert a call, search ahead for a convenient instruction, skip a
branch, or claim that all subsequent instructions have verified.

## One assertion logic, two kinds of proof work

| Judgment seen by the author | Meaning | Existing foundation |
| --- | --- | --- |
| `Γ ⊢ φ` | Mathematical facts and side conditions | [Alaya proofs](../Alaya/Proof) and the existing arithmetic solver |
| `Γ ; Π ; Δ ⊢ Q` | Entailment between assertions in one model | Jingle's proof mode over Noel's BI |
| `Γ ; Π ; Δ ⊢ twp world E e Q` | A spatial goal about a program and its continuation | Noel's total program logic and Carol's evaluation frames |

The last row specializes the second. `Γ` contains ordinary mathematical
variables and facts. `Π` holds reusable hypotheses with the required
persistence evidence. `Δ` holds separately owned assertions. Their
interpretation is a separating product. A spatial handle identifies a
particular occurrence in a scope. Equal predicates or equal observed
integers do not identify occurrences. An address is a value, and owning its
contents is an assertion.

* `IProp` denotes an assertion for the verifier's model. `entails(P, Q)` is
  a proposition about assertions. There is no conversion from a mathematical
  proof of a fact about a location to ownership of that location.
* Start with `emp`, pure embedding, separating conjunction, separating
  implication, quantifiers and persistent assertions. Introduce a pure
  fact only through a proved rule. Keep mathematical conjunction distinct
  from separating conjunction.
* Splitting a separating goal partitions spatial inputs. A case analysis
  may use the incoming context separately in mutually exclusive branches.
  Each branch must establish the required continuation. A join uses a
  checked common assertion. It cannot union the outgoing handle sets.
* Follow the BI's weakening and persistence laws. In an affine logic,
  dropping a hypothesis can be valid. Dropping a handle never proves that
  a lender has recovered its resource. The schedule and the continuation
  still impose their obligations.
* Keep the world, update mask, authoritative heap, loan accounts, freshness
  and stack accounting under checker control. A command cannot upgrade
  safety to total correctness or dismiss a termination obligation.

### What one proof step checks

For `apply(step, hp)` the elaborator resolves a theorem `P ⊢ Q` and the
occurrence `hp : P`. With a remaining context `D` and target `G` the
checker needs two entailments.

```text
P ∗ D  ⊢  Q ∗ D      by monotonicity of ∗ applied to step and identity
Q ∗ D  ⊢  G          by checking the remaining proof with a fresh hq
```

Composition proves the original goal. A tactic that rewrote a list of
names without this derivation would be insufficient. Jingle already
checks this pattern. At a program call, Carol's cut similarly leaves a
continuation for every returned value. A named wand taken from `Δ` must
itself be consumed. A reusable theorem in `Γ` remains available.

Keep three common outcomes distinguishable in diagnostics. A pure side
condition can go to the existing arithmetic prover. A missing spatial
input should report the expected predicate and which inputs have already
been consumed. A missing rule should identify the unavailable public
specification or excluded rule. None of these failures should cause an
explicit proof step to be silently ignored.

## Put each decision with its owner

| Owner | Proposed responsibility |
| --- | --- |
| Alaya surface and elaboration | Bind proof variables, resolve authorized rules, support structured applications, subproofs and source spans. Keep the pure profile usable on its own. |
| Optional BI support | Give `IProp` and entailment a model-dependent interpretation. Reuse Jingle for context splitting, hypothesis selection, framing and wands. A generic lemma such as `map_frame` should require no Rust CFG. |
| Noel and Carol | Supply program rules, masks and certified evaluation positions. Reuse `twp`, `twp_focus` and `twp_wand`. |
| SVR | Choose the actual site, goal, public slots and continuation. Translate typed places and authorized loans into justified user views. Own the call, load, store, return and borrow rules. |
| Rust extension authors | Package combinations of known steps, suggest frames or supply search strategies. Return structured evidence or a plan that the checker can replay. |
| Lean host and kernel | Reconstruct the target and hypotheses, apply permitted rules, check the complete theorem and audit dependencies. |

Begin with a small typed interface for a goal supplied by the host.
An elaborator needs the available names and sorts, the expected conclusion
and the applicable rule signatures. Its output identifies the rule, terms,
selected hypotheses and subproofs. The host checks that application against
the original target. It can also perform goal-directed work such as frame
matching locally. A presentation of an interactive goal for an editor can
be generated on demand. Batch builds need no round trip per instruction.

Use the existing [basis](../Alaya/Language/Basis.lean) and
[proof-module interfaces](modules.md) where their types suffice. Test
model parameters and dependent postconditions explicitly. A closed catalog
entry for one concrete model loses the polymorphism of a theorem quantified
over `[Model]`. Keep model-specific elaboration at the host until a common
interface has a second real use. Keep Noel and MIR imports out of the
mathematical core. A gap in the general handling of binders, rules or
subproofs is a reason to improve Alaya itself.

### Rust extension boundary

The [current macro](../crates/alaya-macros/src/lib.rs) captures the tokens
inside `proof!`. A Rust macro can expand to a whole existing `proof!`
block. Rust does not automatically expand arbitrary macros inside that
captured language. The [inline reader](../crates/alaya-elab/src/language/inline.rs)
currently understands automatic evidence, holes, earlier facts and
applications.

Allow a Rust library to elaborate derived commands to the same checked
applications used by ordinary authors. A good experiment is a command
that decomposes a known predicate, applies a registered rule and frames
the remaining assertions. Test it on a second predicate and an unrelated
downstream project. If a library needs to serialize Lean tactics, simulate
ownership with booleans, or duplicate the verifier's state to do this,
repair the interface. The number of changed core files is a poor measure
of extensibility.

A new representation of a proof or a new search heuristic can often live
entirely in Rust. A new semantic rule must have a checked derivation in
the selected interpretation. A new primitive needs a meaning supplied by
the host. The certificate cannot install that meaning or authorize a theorem.

## The bridge to executable Rust

There are two separate integration points.

1. **Public spatial proofs.** [`FunctionSpec` and `Satisfies`](../Svr/Logic/Program/Spec.lean)
   already describe a call on the caller's heap. Start with the
   [standard typed interpretation](../Svr/Logic/Program/Contract.lean)
   derived from the exported provider. A user can prove a different view
   by consequence and framing. For a sequence the proof must establish
   the next precondition for every result. It must respect the same
   addresses and the available stack capacity. A reusable, abstract
   predicate needs its own introduction and elimination lemmas.
2. **An open MIR proof.** The [current goal](../Svr/VC/Point.lean) wraps
   a `Prop` over observed values. [`StmtWP` and `Invoke`](../Svr/Logic/Program/Function.lean)
   quantify over actual frames, heaps, permissions and caller stacks.
   A public theorem about a top-level `.call` alone cannot justify
   executing an internal call under an arbitrary pending stack.
   Derive a local rule from the [instruction and continuation rules](../Svr/Logic/Program/Rules.lean)
   at an inspected site. It must identify the exact precondition that
   the user can help establish and how each resulting postcondition
   resumes the checked suffix.

The second point is the main proof obligation of the design. For a first
marker, expose only the entailment needed to adapt an owned field to a
known call precondition. Prove both directions of the handoff.

* Before the proof, the current ownership and the access proof must
  justify exposing the selected assertion and hiding the remainder.
  [`executing`](../Svr/Logic/Program/World.lean) protects an explicit
  footprint. Any exchange between that guard and an exposed field
  must preserve compatibility with every external frame. Duplicating
  the field alongside the old guard would be unsound.
* After the proof, a checked result has to supply the resources expected
  by the existing call rule, with the correct lifetime obligations, and
  reestablish the protected continuation for every possible result.
  If this needs a more general form of `Triple`, generalize that rule
  before exposing a command to users. A proof-only step cannot modify
  physical bytes, advance the program counter or end a loan.
* Keep the [site identity and visibility checks](../Svr/Spec/Sites.lean)
  and [permission replay](../Svr/VC/Inspect.lean). A visible Rust place
  is a candidate for a view. The authority for that view must come from
  the proof. A reusable [borrow rule](../LifetimeLogic/Noel/Borrow.lean)
  can expose `P(x)` and a restoration wand. Only the verified schedule and
  its interpretation can supply an actual release permission.

For a shared CFG row, check the goal for every incoming state or prove a
common invariant. Reuse should bind to the source, site, permission and
resource context, continuation, model, rule set and public specifications.
Always check a proposed proof against the freshly reconstructed goal.
A failed command must restore all consumed hypotheses and pending goals.
Diagnostics should show the source operation, selected inputs, missing
resources and outstanding restoration or termination obligations.

## What the feasibility checks established

An isolated copy of commit `ae51ba3` used the pinned Noel and Jingle
dependencies. The first probe proved `mapFrame` over an arbitrary BI
without a Rust language or an SVR import. The program probes made the
Noel language definition reducible, registered `Language.EvalFrame.seq`
for the concrete `Expr.seq` constructor and adjusted one simplification
in the instruction proof. These changes were confined to that copy.

| Probe | Checked result | Rejected alternative |
| --- | --- | --- |
| Two calls | Use the `inc` spatial theorem generated by `cargo alaya` at 0 and 1, supplying the same addresses and framing arbitrary `R`. | Give only `R` to the first call. |
| Field restoration | Lend one field, store a new value, read it and use the restoration wand to recover the updated owner. | Read the old value using the post-write resource without proving equality. |
| Rust macro composition | An outer macro emits a complete inline proof for guarded arithmetic. | The same macro name inside a captured block has no registered proof-language meaning. |

The Lean probes checked actual rules and their dependencies. They establish
that the existing proof engine can manipulate the spatial interface. An
Alaya elaborator for these resource proofs and a sound handoff at an internal MIR marker remain to
be built.

## Implementation order

1. **Two public calls and an independent frame.** Register the concrete
   sequencing evaluation frame with Carol. Check two instances of the
   [generated mutable contract](../tests/differential/programs/Inline.lean)
   under arbitrary `R`. Verify that handing over only `R` fails.
2. **A reusable Alaya entailment.** Implement the `map_frame` shape above,
   decomposition, exact application and a hole display. Reject a duplicated
   resource and an escaped branch-local handle. Compare the ordinary
   authored proof with one generated by a Rust helper.
3. **One actual marker.** Expose a call-precondition entailment for a
   mutable field. Preserve its neighbor, prove a pure side condition, use
   the real call and resume the suffix. Make a changed field, a moved
   place, a wrong callee and a post-write use of stale contents fail.
4. **Borrow and control flow.** Add a checked restoration rule and nested
   reborrowing. Extend loop invariants with spatial assertions while
   preserving the [decrease proof](../Svr/VC/Loop.lean). Test missing
   restoration, incompatible branches and a nondecreasing back edge.
5. **Downstream extension and replay.** Package a derived tactic and an
   abstract resource predicate outside the toolchain. Verify both with
   `cargo alaya`. Recheck a changed implementation, reject changed public
   rules and replay attempts with forged inputs. Add general extension
   hooks only for capabilities that the experiment shows are missing.

These stages can proceed without adding a function opt-in attribute or
changing the behavior of unannotated functions. Keep examples and
negative cases in downstream projects and tests.
