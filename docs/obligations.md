# What is a proof program?

A theorem author can write a symbolic branch and call a Rust loop in the
same file. They have different meanings. Treat each procedure according
to the question its caller asks.

| Object | Question | Evidence |
| --- | --- | --- |
| Mathematical expression | What is its value in a chosen library? | A typed term and its denotation. |
| Structured proof | Which local claims must hold, and how do they yield the public claim? | Scoped obligations, coverage and reconstruction. |
| Search procedure | Can this algorithm find evidence? | A candidate certificate that must pass independent replay. |
| Rust implementation under verification | What can this particular program do? | A semantics of executions, a relation to the mathematical values and a proof about this implementation. |

Alaya checks mathematical claims and their derivations. A producer may
offer several ways of writing a proof. The examples below distinguish
guarantees that need additional inputs.

## The same certificate can come from different sources

Suppose the target is true, but the author also wrote an assertion that
zero equals one. The [Rust proof language](language.md)
rejects that body. An alternative producer can ignore the assertion and
prove the public target using `True.intro`. Given just the target and that
proof, the checker has answered its question correctly.

If you need to check the whole script, fix a list or tree of required
obligations independently of the component that is trying to solve them.
Give each obligation its local context, source location and allowed
dependencies. Require a checked root for every required obligation, even
for an assertion that contributes nothing to the final proof. Also check
that the obligations correspond to the source. A list supplied by the
same untrusted parser could omit the assertion.

### A reusable interface for proof structures

Write a local task as `Γ ; Δ ⊢ P`. Variables in `Γ` are arbitrary values
of their declared types. Assumptions in `Δ` are propositions about these
variables. For a fixed interpretation, [validity](../Alaya/Proof/Judgment.lean)
means that every type and variable assignment satisfying the assumptions
also satisfies `P`.

To refine a task, describe its children and how evidence for **all** the
children yields evidence for the parent. Contexts may differ between
children. This accommodates a calculation whose lines are equalities,
an induction with two different local contexts, or a procedure that
searches for a single lemma.

[Plan.sound_judgment](../Alaya/Proof/Plan.lean) proves the
semantic composition principle. Each refinement supplies a validity
preservation proof. `Plan.Covered` requires validity of every leaf.
Consequently the root is valid. The theorem assumes the plan has been
chosen correctly. It does not verify the parser or assign source locations.
For a procedure that only promises a proof of the root, the final
certificate suffices and no plan is part of the wire format.

## A small language with verification conditions

The [optional Lean model](../Svr/Logic/Symbolic/Block.lean) uses
two continuations. Let `V(s,K,R)` denote the obligations for a block
`s`. The proposition `K` applies on normal fallthrough and `R(x)` on
returning a value. For a theorem with an existential result, set `K` to
false so that every reachable path must supply a witness.

| Block | Obligations |
| --- | --- |
| Skip | `K` |
| Run `s`, then `t` | `V(s,V(t,K,R),R)` |
| Return `x` | `R(x)` |
| Establish `p` | `p ∧ (p → K)` |
| Call a proved implication `p → q` | `p ∧ (q → K)` |
| Split on `p` with a proof of coverage | `(p → V(s,K,R)) ∧ (¬p → V(t,K,R))` |
| Open a witness satisfying `Q` | `(∃ x, Q(x)) ∧ ∀ x, Q(x) → V(body(x),K,R)` |

A witness is local to its continuation. A theorem promising a value
greater than `n` can use `n + 1`, yet a caller receiving only the
existence theorem must work for **every** possible witness. A freely
chosen assumption is unavailable. Local assumptions come from declared
premises or a rule such as implication introduction.

The [independent big-step semantics](../Svr/Logic/Symbolic/Semantics.lean)
gives each block possible outcomes of fallthrough, return or failure.
`Safe` excludes failure and requires the appropriate continuation for every
outcome. `total` proves there is an outcome, including when there is no
witness. `safe_of_obligations` proves sufficiency. With classical reasoning,
`obligations_of_safe` gives the converse. Hence for any precondition `P`,

```text
(P → Safe s K R) ↔ (P → V(s,K,R)).
```

This is a weakest-precondition result for the finite symbolic fragment,
ordered by implication. `Block.reconstruct` separately derives the public
conclusion. [Tests](../tests/lean/SvrTest/Block.lean) include an unreachable
assertion after return, a missing witness and a witness choice with both
good and bad outcomes. The model explains the proof obligations. Canonical source replay has
a separate [correspondence theorem](../Alaya/Language/Surface/Function.lean).

## Contracts and local replacement

`import Svr.Logic` provides the symbolic block model and the
[executable semantics](../Svr/Logic/Symbolic/Interpretation.lean). The proof language
uses [general logical rules](../Alaya/Logic.lean) independently of SVR.

A [relational contract](../Svr/Spec/Contract.lean) has precondition
`pre x` and postcondition `post x y`. A total logical provider owes
`∀ x, pre x → ∃ y, post x y`. A relation that constrains only normal
returns also needs a separate totality proof to justify a logical call.
A call requires `pre x ∧ ∀ y, post x y → K y`. The
[call and local contract rules](../Svr/Logic/Symbolic/WP.lean) establish
that obligation from the two-continuation model above.

A [logical return](../Svr/Logic/Symbolic/Return.lean) can introduce
a concrete value by `ret` or use `conclude Q` at an existential goal.
For a checked provider, [implementation](../Svr/Logic/Symbolic/Composition.lean)
equates calling through the contract with proving the precondition
and binding the implementation at its postcondition. `byExistence`
specializes this result to an abstract existential proof. Neither
operation provides a way to compute the witness. For example,

```lean
import Svr.Logic
open Svr.Spec Svr.Logic

example (A : Type) (r s : A → Prop) (h : ∃ a, r a)
    (step : ∀ a, r a → s a) : wp (bindAt (conclude r) r ret) s :=
  (wp_bindAt ..).mpr ⟨(conclude_post r).mpr h, step⟩
```

[Sequence](../Svr/Logic/Symbolic/Sequence.lean) gives the substitution law
for a plain bind. Binding at a declared postcondition additionally hides
private choices from the continuation. `replace_under` permits a new
provider at the same postcondition under every valuation of the visible
context. [Plan.Context.coverage](../Alaya/Proof/Context.lean) separately
shows that replacing a subtree at any depth retains all sibling tasks.
The hole index fixes the task, which may carry its local context,
permitted dependencies and binder interface. Equality is needed only
to select a branch index. The plan theorem assumes a fixed validity
predicate and sound refinements. A concrete front end is responsible
for assigning the right task to each position.

[Recursion](../Svr/Logic/Symbolic/Recursion.lean) admits recursive calls
only at strictly smaller keys. Its induction motive quantifies over the
remaining arguments. [Tests](../tests/lean/SvrTest/Program.lean) change an
accumulator at each call, reject a self-call, check a context with an
impossible sibling and audit the transitive axioms of the public proofs.

### Recursion and loops

The [list proof](../experiments/proof-strategies/src/lists.rs) uses a registered induction
theorem. The call on `tail` instantiates the current induction hypothesis.
The step has no right to assume the theorem on the original list.
A search procedure such as `strip_zeros` can loop over syntax, backtrack
or fail. Failure produces no theorem. A diverging search cannot prove a
proposition by failing to return.

These verification conditions are one option for a proof language. The
[certificate instructions](protocol.md#instructions) describe the finished
derivation. They need no instruction to run a loop or manage a work queue.

## What would it take to verify the simplifier?

The [Rust simplifier](../experiments/expression-transforms/programs/expressions/src/simplifier.rs) removes additions
of zero. For one input and a proposed output, a producer can prove they
evaluate equally in every environment. Separately, the
[mathematical model](../examples/laws/lean/Laws/Math/ExpressionModel.lean) defines
simplification for all expressions. A [saved proof](../tests/lean/AlayaTest/ModelReplay.lean)
establishes the model theorem and lets another proof reuse it.

Neither result identifies the output of an execution. For example, both
`x + 0` and `0 + x` evaluate to `x`. The mathematical simplifier returns
`x` on the first input. Substituting `0 + x` preserves the equality and
changes the reported computation.

To reason about the Rust implementation, fix a program and configuration
`F, κ`, a relation `Rep(v,e)` between Rust values and mathematical
expressions, and an execution relation that distinguishes return, panic
and other relevant outcomes. A normal-return theorem could have the form

```text
Rep(v, e) ∧ Runsκ(F, v, Return(w))
  → ∃ e', Rep(w, e') ∧ ∀ ρ, eval(e, ρ) = eval(e', ρ).
```

Using the theorem for one particular result still requires evidence of
that execution or an equivalent computation in a proved model. Also show
that interpretations of the same output agree, at least up to the chosen
equivalence. Prove termination and absence of failure separately when a
total mathematical function is required. The [verified visitor](programs/runtime.md)
implements this argument for a specific [Rust module](../experiments/expression-transforms/programs/expressions/src/simplifier.rs).
The [source and execution proof](../experiments/expression-transforms/lean/Transforms/Runtime/Correct.lean) uses
that module's representation and the supported execution model.
