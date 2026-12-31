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

SVR checks rows indexed by the control point, storage and live loans. The
[planner](../Svr/VC/Plan.lean) proposes a finite graph with shared successors.
The [checker](../Svr/VC/Inspect.lean) fetches the actual instruction and
checks the permission events at its location. Each edge has to lead to
the row for the control and permission state it produces. The row rank records the depth of acyclic dependencies.
Loop termination requires a separate checked decrease proof. Reordering, omitting or inventing a successor
changes the proposition to prove.

A [condition](../Svr/VC/Rules.lean) takes an observation of the current fields and the function's
postcondition `K`. Write `D(s)` for the corresponding successor demand
with `K` fixed. The conditions below abbreviate the checks at each instruction.

| Instruction | Required evidence |
| --- | --- |
| Return | The result has the declared width and range, and satisfies `K`. |
| Fault | `False` |
| Jump | `D(s)` at the target. A missing successor fails. |
| Assign | The exact result fits the target slots, then `D` holds for the updated observation. |
| Guard `P` | `P ∧ (P → D(s))` |
| Switch | Each arm under its key equality, then the default under the remaining inequalities. |
| Call | The public precondition and the continuation for every permitted output, after publishing its writes. |
| `proof!` | The remaining demand at that point, with every local assertion proved before use. |

A [proof marker](../Svr/VC/Point.lean) with the local claim `P` adds
`P ∧ (P → rest)`. A true suffix leaves the first conjunct intact.
The [obligation tests](../tests/lean/SvrTest/Obligations.lean) exercise
failed assertions, early returns, missing edges and untaken branches.
The [plan tests](../tests/lean/SvrTest/Plan.lean) also mutate shared rows.

[`Proves.row`](../Svr/VC/Soundness.lean) combines checked successor
proofs using the statement rules. Its conclusion supplies
[`StmtWP`](../Svr/Logic/Program/Function.lean) whenever the condition
holds. `certify` uses the entry proof and the discharged condition to
establish `CFGCorrect`. The [program rules](../Svr/Logic/Program/Rules.lean)
derive the execution guarantee from Noel's total weakest precondition.
The condition is sufficient. A range check can reject an operation for
which the machine would compute a wrapped value.

An [inline call proof](proof-mode.md#frame-a-rust-call) also requests
a spatial partition. [Inspection](../Svr/VC/Inspect.lean) checks its
inputs against the actual loan list in argument order. Every retained
occurrence and every fresh result must be returned exactly once.
[`Partition.frame`](../Svr/Logic/Program/Frame.lean) takes the
retained fields out of the execution guard and carries them separately
through the provider's computation. The [call rule](../Svr/Logic/Program/Call.lean)
then collects them and restores the lent fields with their returned
values. This step still requires the same mathematical condition above.

## Contracts and local replacement

A [contract](../Svr/Spec/Contract.lean) relates a legal input `x` to the
outputs `y` permitted by `post x y`. Three questions matter.

* `Valid` requires some such `y` for each legal input.
* `Refines run` requires each normal result of `run` to satisfy the relation.
  Using `call_run` additionally takes evidence that the implementation returns.
* `call x K` requires `pre x ∧ ∀ y, post x y → K y`. A client must handle
  every permitted result. By itself this formula cannot rule out an empty
  output relation.

The [linker](../Svr/Link/Binding.lean) checks the identity, available stack
capacity and [provider proof](../Svr/Logic/Program/Provides.lean) at each
import. `Provides.call` supplies an invocation rule under an arbitrary
caller stack. [Total adequacy](../Svr/Logic/Program/Adequacy.lean)
then supplies an actual return and rules out a vacuous postcondition on
legal inputs. A replacement may choose a different result if
it implements the same public interface. The
[contract tests](../tests/lean/SvrTest/Program.lean) check both an empty
relation and a client trying to select a particular Boolean.

The [spatial specification](../Svr/Logic/Program/Spec.lean) generalizes
the precondition and postcondition to Noel assertions. `Satisfies.sequence`
requires an entailment from the first postcondition to the second
precondition for each output on the same heap. The caller can keep an
independent frame. The [typed interpretation](../Svr/Logic/Program/Contract.lean)
adds field ownership and stack capacity to the mathematical clauses.

`Contract.andThen` composes two relations. The second call must accept
all intermediate results. [The borrowing tests](../tests/integration/borrowing/lean/BorrowTest/Resource/Effect.lean)
add a protocol transition and a spatial frame to each successful execution.

For mathematical proofs, [Alaya.Logic](../Alaya/Logic.lean) supplies cut
and existential elimination. [Plan.Context.coverage](../Alaya/Proof/Context.lean)
shows that replacing a subtree retains its sibling tasks. The front end
is responsible for assigning the right task at each position.

### Recursion and loops

A [control-flow back edge](../Svr/VC/Loop.lean) may use the header
hypothesis only after a physical step with the same postcondition and a
preserved invariant. A total proof additionally requires a strictly
smaller measure. An explicit measure is always checked. The [planner](../Svr/VC/Plan.lean) can
suggest a counter and bounds. A [declared spatial invariant](../examples/proof-mode/examples/transfer.rs)
requires the selected fields on entry and at every reachable back edge.
A false initial test still needs the entry proof. The [plan tests](../tests/lean/SvrTest/Plan.lean) reject
missing induction hypotheses and altered edges. The executable checks
include [nested loops and explicit invariants](../tests/differential/programs/annotated_loops.rs).

The [code table](../Svr/Semantics/Program.lean) also permits recursive
calls. [Open recursion rules](../Svr/Logic/Program/Recursion.lean) use a
well-founded relation on invocations. A separate input-dependent budget
bounds stack use. The [Lean tests](../tests/lean/SvrTest/Recursion.lean)
cover total correctness for a loop and a recursive function. For
[direct Rust recursion](programs/pure.md#recursive-functions), Cargo groups
mutually dependent definitions. The [link proof](../Svr/Link/Recursive.lean)
checks slot lookup, strictly smaller recursive arguments and available
stack on every call. Even a WP proof must cover finite stack use.

The [list proof](../examples/proofs/src/structural.rs) uses a registered induction
theorem. The call on `tail` instantiates the current induction hypothesis.
The step has no right to assume the theorem on the original list.
A search procedure can loop over syntax, backtrack
or fail. Failure produces no theorem. A diverging search cannot prove a
proposition by failing to return.

These verification conditions are one option for a proof language. The
[certificate instructions](protocol.md#instructions) describe the finished
derivation. They need no instruction to run a loop or manage a work queue.
