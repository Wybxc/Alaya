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

## Verification conditions on Rust control flow

SVR checks one row per reachable program point and borrow state. The
[planner](../Svr/VC/Plan.lean) proposes a finite graph with shared successors.
The [checker](../Svr/VC/Inspect.lean) fetches the actual instruction and
checks the permission events at its location. Each edge has to lead to
the row for the control and permission state it produces. The certificate
also checks decreasing ranks. Reordering, omitting or inventing a successor
changes the proposition to prove.

A [demand](../Svr/VC/Rules.lean) takes the current store and the function's
postcondition `K`. Write `D(s)` for the corresponding successor demand
with `K` fixed. The conditions below abbreviate the checks at each instruction.

| Instruction | Required evidence |
| --- | --- |
| Return | The result has the declared width and range, and satisfies `K`. |
| Fault | `False` |
| Jump | `D(s)` at the target. A missing successor fails. |
| Assign | The exact result fits the target slots, then `D` holds for the updated store. |
| Guard `P` | `P ∧ (P → D(s))` |
| Switch | Each arm under its key equality, then the default under the remaining inequalities. |
| Call | The public precondition and the continuation for every permitted output, after publishing its writes. |
| `proof!` | The remaining demand at that point, with every local assertion proved before use. |

A [proof marker](../Svr/VC/Point.lean) with the local claim `P` adds
`P ∧ (P → rest)`. A true suffix leaves the first conjunct intact.
The [obligation tests](../tests/lean/SvrTest/Obligations.lean) exercise
failed assertions, early returns, missing edges and untaken branches.
The [plan tests](../tests/lean/SvrTest/Plan.lean) also mutate shared rows.

[ValidPlan.sound](../Svr/VC/Soundness.lean) turns the discharged demand
into an execution of the original graph with a checked loan history.
The [Noel lifting rules](../Svr/Logic/Program/Lifting.lean) derive a total
weakest precondition from those machine steps. The VC is a sufficient
condition. For instance, its range check can reject an operation that
the machine can execute with a wrapped result.

## Contracts and local replacement

A [contract](../Svr/Spec/Contract.lean) relates a legal input `x` to the
outputs `y` permitted by `post x y`. Three questions matter.

* `Valid` requires some such `y` for each legal input.
* `Refines run` requires each normal result of `run` to satisfy the relation.
  Using `call_run` additionally takes evidence that the implementation returns.
* `call x K` requires `pre x ∧ ∀ y, post x y → K y`. A client must handle
  every permitted result. By itself this formula cannot rule out an empty
  output relation.

The [linker](../Svr/Link/Provides.lean) requires a provider with a successful
execution on each legal input. `Provides.call` applies the client's proof to
that execution's own result. A replacement may choose a different result if
it implements the same public interface. The
[contract tests](../tests/lean/SvrTest/Program.lean) check both an empty
relation and a client trying to select a particular Boolean.

`Contract.andThen` composes two relations. The second call must accept
all intermediate results. [The simplifier](../experiments/expression-transforms/lean/Transforms/Resource/Boundary.lean)
uses `call_andThen` to prove the composed contract and `call_run` twice
to exhibit both executions. [The borrowing tests](../tests/integration/borrowing/lean/BorrowTest/Resource/Effect.lean)
add a protocol transition and a spatial frame to each successful execution.

For mathematical proofs, [Alaya.Logic](../Alaya/Logic.lean) supplies cut
and existential elimination. [Plan.Context.coverage](../Alaya/Proof/Context.lean)
shows that replacing a subtree retains its sibling tasks. The front end
is responsible for assigning the right task at each position.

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
