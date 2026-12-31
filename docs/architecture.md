# How SVR verifies Rust

[Self-verified Rust](../Svr.lean) (SVR) verifies a function against the
control-flow graph (CFG) extracted from rustc. [Alaya](../Alaya) supplies
the proof language. [LifetimeLogic](../LifetimeLogic) defines legal loan
transitions. The three libraries have separate build targets.

The [development roadmap (中文)](roadmap.md) tracks correctness modes,
semantic types and verification automation.

## What depends on what?

| Module | Responsibility |
| --- | --- |
| [`Alaya.Language`](../Alaya/Language) | Check mathematical proof expressions, rule permissions, definitions and evidence under a selected interpretation. |
| [`LifetimeLogic`](../LifetimeLogic.lean) | Define permission states, protocol steps, suspension, restoration and observations of released loans. |
| [`Svr.Rust`](../Svr/Rust/CFG.lean) | Represent typed places, statements, basic blocks, calls and program points. |
| [`Svr.Semantics`](../Svr/Semantics) | Execute the CFG on a Radium heap with a shared code table, frames and a call stack. Emit events as part of each step. |
| [`Svr.Spec`](../Svr/Spec) | Define mathematical predicates, public contracts, returned views and proof inputs, including [borrow facts](../Svr/Spec/Facts.lean). |
| [`Svr.Link`](../Svr/Link/Binding.lean) | State what a provider must prove and what a client may assume at each import slot. |
| [`Svr.Logic`](../Svr/Logic) | Connect machine steps to permissions, ownership, partial and total weakest preconditions and adequacy. |
| [`Alaya.BI`](../Alaya/BI/Basis.lean) | Interpret Alaya resource propositions and native inference rules in Noel BI. |
| [`Svr.VC`](../Svr/VC) | Build and check obligations for program points, including all normal successors. |
| [`Svr.Protocol`](../Svr/Protocol) | Decode compiler data, certificates and reuse proposals. Encode receipts for the driver. |
| [`Svr.Verification`](../Svr/Verification) | Check proof inputs, certify the original graph, bind providers and export theorems. |
| [`Svr.Verify`](../Svr/Verify.lean) | Run proof and program checks with the host's selected Lean modules and basis. |

The execution machine imports Rust syntax and the Lean libraries it needs
for data and computation. It can run a faulty program independently of a
proof search or a permission check. Alaya's [logical rules](../Alaya/Logic.lean)
work independently of executable blocks, Rust types and the borrow checker.
Mathematical cut uses implication elimination. [BI laws](../Alaya/BI/Logic.lean)
use Noel's entailment, separating conjunction and wand rules directly.
Sharing syntax and proof evidence leaves structural rules with each logic.

### What does a proof variable mean?

An **evidence** variable can name a theorem such as `entails(p, q)`.
The theorem can be used at more than one application. An **occurrence**
is one input in a derivation, for example the particular `p` supplied
to one application. The **judgment** determines which operations justify
the resulting proof. A tuple can construct a conjunction, introduce an
existential witness or combine proofs over separate BI inputs.

The [evidence parser](../crates/alaya-elab/src/language/evidence/parse.rs)
checks an expression against that judgment. Function bodies, nested
proofs and local theorems have the same [binding rules](../crates/alaya-elab/src/language/functions/binding.rs).
A closure at an implication introduces a premise. At a BI entailment
the [spatial elaborator](../crates/alaya-elab/src/language/evidence/parse/spatial.rs)
names occurrences and proposes a derivation using the BI library. The
`intro()` binding is shorthand for a closure. An ordinary theorem may
introduce an entailment in the middle of a proof, and spatial proofs
can use ordinary local equalities and theorem applications.

[Application](../crates/alaya-elab/src/language/evidence/parse/application.rs)
infers parameters from the signature, goal and known premises. Type
inference can inspect a premise without committing to its proof. Every
explicit operand must still supply evidence. Only a requested hole
starts a search for evidence. The [independent checker](../Alaya/Proof/Kernel/Validate.lean)
reconstructs the statement and checks the proof against the submitted
claim. [Other judgments](../examples/proofs/examples/judgments.rs) can
use the ordinary library directly. An order-sensitive context and a
union of possibly overlapping sets require different rules.

## How does LifetimeLogic relate to RefinedRust?

Both systems have to justify what a borrower may access and what the lender
recovers. For example, writing through a reborrow can change the value that
the parent observes when access resumes.

[RefinedRust §5.4 and §6](https://plv.mpi-sws.org/refinedrust/paper-refinedrust.pdf#page=18)
interpret a refined type system in Iris. Its front end translates Polonius
information into lifetime operations. RustBelt's full borrow splits ownership
of a separation logic assertion across time. A live token permits access and
a proof of death lets the lender recover the assertion. RefinedRust's
[pinned borrow](https://plv.mpi-sws.org/refinedrust/appendix.pdf#page=5)
distinguishes the current assertion from the one owed to the lender.

In SVR the corresponding responsibilities live at three boundaries.

* The [compiler adapter](../crates/svr-rustc/src/borrowck.rs) supplies loan
  identities and program points from rustc's region inference. A region
  index alone grants no resource. [SVR](../Svr/Logic/Borrow/Protocol.lean)
  translates actual machine events, including the address and width of an
  access, into language-independent operations.
* [LifetimeLogic](../LifetimeLogic/Protocol.lean) defines legal transitions
  on a permission graph for exclusive and shared loans. [Replay soundness](../LifetimeLogic/Soundness.lean)
  connects executable checks to these rules. [Realization](../LifetimeLogic/Realization.lean)
  relates the graph to cells and records the values read at release.
  The separate [Observation](../LifetimeLogic/Observation.lean) abstraction
  quantifies over all legal completions and needs an actual completion to
  resolve a claim. A returned reference can still be written before release.
* [LifetimeLogic.Noel](../LifetimeLogic/Noel.lean) uses a named Noel heap
  cell to hold the permission graph and generation of each activation.
  [The stack rules](../Svr/Logic/Borrow/Noel.lean) follow the checked
  transitions and the values observed at expiration. A separate
  [heap role](../Svr/Logic/Memory/Interpretation.lean) describes the
  authoritative state and the resources owned by each client.

[Borrowing an assertion](../LifetimeLogic/Noel/Borrow.lean) exposes
`P x` and a wand that consumes a ticket and `P y` to restore `Q y`.
The rule supports reborrowing and a final value supplied by the client.
The [returned field rules](programs/borrowing.md) instantiate it for
memory. A general correspondence between this protocol and RefinedRust's
pinned borrow, or a translation from every Rust lifetime, remains open.

## How is the logic organized?

The division between [Radium](https://gitlab.mpi-sws.org/lgaeher/refinedrust-dev/-/tree/16087d8b56d59b745c459b4b2583a366f667af9c/theories/refinedrust/radium)
and [Rust typing](https://gitlab.mpi-sws.org/lgaeher/refinedrust-dev/-/tree/16087d8b56d59b745c459b4b2583a366f667af9c/theories/refinedrust/rust_typing)
inspired the separation of the machine, its logic and rules for individual
Rust types. SVR uses Noel and Lean for these layers.

| Module | Responsibility |
| --- | --- |
| [Semantics.Radium](../Svr/Semantics/Radium.lean) | Describe scalar layouts, bytes, pointer provenance, locks and allocation history independently of the Rust CFG and the logic. |
| [Semantics.Boundary](../Svr/Semantics/Boundary.lean) | Define calls on a supplied heap, active machines, client reads and writes, observations and sequences. |
| [Logic.Memory](../Svr/Logic/Memory) | Interpret authoritative heaps, allocation metadata and independent regions. Prove lookup, update, exclusivity and preservation. |
| [Logic.Types](../Svr/Logic/Types) | Refine a value into bounded machine words and any extra resources. Copy, sharing and trivial destruction have separate laws. |
| [Logic.Places](../Svr/Logic/Places) | Interpret storage exactly once, split products and slices, and compute initialization and access from the current frame and loan ledger. |
| [Logic.Typing](../Svr/Logic/Typing) | Relate Rust layouts, typed fields, pointer results and observations to the supplied and returned ownership. |
| [Program.Language](../Svr/Logic/Program/Language.lean) and [World](../Svr/Logic/Program/World.lean) | Instantiate Noel with the physical heap and combine the memory and lifetime roles. |
| [Program.Rules](../Svr/Logic/Program/Rules.lean) | Prove open fragments by composing a physical step, authorization, frame preservation and the remaining proof. |
| [Program.Frame](../Svr/Logic/Program/Frame.lean) | Expose and recover exclusive field ownership while preserving the caller's external frame. |
| [Program.View](../Svr/Logic/Program/View.lean) | Interpret an assertion in a BI and connect it to the selected fields and their observed values. |
| [Program.Checkpoint](../Svr/Logic/Program/Checkpoint.lean) | Expose a local assertion at a program point, apply a checked entailment and recover the execution guard. |
| [Program.Function](../Svr/Logic/Program/Function.lean) and [Call](../Svr/Logic/Program/Call.lean) | Derive statement, invocation and call rules under the actual caller stack. |
| [Program.Spec](../Svr/Logic/Program/Spec.lean) and [Contract](../Svr/Logic/Program/Contract.lean) | Define arbitrary spatial preconditions and postconditions and derive the standard typed contract. |
| [Logic.Derived](../Svr/Logic/Derived) | Relate observations and arithmetic side conditions to physical execution. |
| [Logic.Borrow](../Svr/Logic/Borrow.lean) and [MutRef](../Svr/Logic/MutRef.lean) | Interpret the permission stack, reborrows and restoration of a returned field. |
| [VC.Rules](../Svr/VC/Rules.lean) and [VC.Soundness](../Svr/VC/Soundness.lean) | Check that local side conditions suffice to apply the statement rules at each fetched instruction. |

[Correctness](../Svr/Logic/Program/Correctness.lean) selects Noel's `wp`
or `twp` with the same state interpretation, mask and postcondition.
[Scope](../Svr/Logic/Program/Scope.lean) records which unfoldings of the
judgment a subproof may use. A physical step admits the immediately
earlier unfoldings. A logical checkpoint preserves the current scope.
For WP, proving every observation suffices by the greatest fixed point
rule. For TWP, recursive use at the same stage requires a separate
well-founded argument. The derived judgment
`StmtWP` covers a Rust instruction and the continuation through return to
its caller. `Triple.step` proves a step with its audit record and preservation
of every admitted frame. `Invoke` allows an arbitrary caller and supplies
a new activation. Its proof uses a stack reservation. The sequential
machine keeps a single reservation while independent heap fragments
can be passed separately.

A [`FunctionSpec`](../Svr/Logic/Program/Spec.lean) assigns Noel assertions
to the arguments and to the arguments together with the returned output.
`Satisfies` proves the call rule. Frame, consequence and sequence let a
client keep unrelated ownership and feed one result into the next call
on the same heap. A [`PublicSpec`](../Svr/Spec/Public.lean) records the
signature, mathematical clauses and optional spatial assertions before
and after the call. `typedSpec` interprets the selected fields under
these assertions and retains the other borrowed fields exactly once.
`View.declared_eq` relates the two parts to the ownership required by
the calling convention. The caller must also supply stack capacity. `pureFrame` specializes this rule when there are no borrowed
inputs. The [client proof](../tests/differential/programs/Inline.lean)
uses a generated mutable contract twice with an arbitrary frame.

A second specialization of `FunctionSpec` is
[`Conditions.spec`](../Svr/Logic/Program/General.lean). Its entry and
exit retain the fixed ABI resources and include an additional predicate
chosen by the user. `Conditions.pre` receives an interpretation of cells
and the input observations. `Conditions.post` also receives the returned
observations. A predicate can recursively own as many cells as its
mathematical argument describes. The proof is parametric in the BI.
At a physical call, SVR instantiates it with the cell interpretation of
the actual slice bases and allocation identities. An indexed access needs
both a bound and ownership of the selected cell or its enclosing array.
[Slice reborrows](../Svr/Semantics/Call.lean) retain the element type
and may give up write access. Multiple shared arguments can select
the same base. The [call rule](../Svr/Logic/Program/Invoke.lean) projects
both arguments onto the same interpretation of cells. Each spatial
precondition still consumes its own footprint.

The [general contract frontend](programs/predicates.md) packages
these predicates as an indexed [`Procedure`](../Svr/VC/Procedure.lean).
The [typed field view](../Svr/Spec/Public.lean) remains available for
automatic scalar and fixed-loan proofs. `SpatialFormula` selects portions
of these fixed fields. User definitions live in Alaya archives and have
no cases in that syntax. Both interfaces give clients an invocation rule
on the same Noel machine.

For [operation parameters](proof-mode.md#call-an-operation-twice)
the compiler [traces copies](../crates/svr-rustc/src/mir/operations.rs)
to their unique source. A pointer occupies its Rust layout and contributes
no integer observation. A formal call uses a public slot. An application
binds parameters to actual rustc identities. The [linker](../Svr/Link/Resolve.lean)
closes the same CFG over each binding and checks `Refines` for any change
in contract. A [provider index](../Svr/Verification/Assertions/Apply.lean)
may select or reorder components of the promised ghost parameters.
The [refinement theorem](../Svr/VC/Procedure.lean) must prove both
the provider precondition and the continuation for all its possible
returns. A client with no bindings exports `OpenSpatial` for every
image satisfying the slots. Only closed images get runners. A totality
proof further requires a checked TWP guarantee.

[Generic FnMut clients](../examples/getting-started/examples/map.rs) use
the same slots. The receiver is an exclusive loan of a tuple describing
the captured fields. The driver checks the callee's generic substitution
and uses the closure's actual Rust offsets for that tuple. A different
field order, layout or access mode must satisfy exactly the same ABI
check as a function pointer binding. The [independent proof](../tests/differential/programs/Map.lean)
uses the same open client with two distinct closure bodies.

### How does a proof module apply to a Rust program?

The [proof mode](proof-mode.md) uses one [BI rule](../Alaya/BI/Logic.lean)
to account for a frame across a step. Given a precondition `P`, a
postcondition `Q(x)` and a continuation `K(x)`, `obligations_iff` proves

```text
G ⊢ P ∗ (∀ x, Q(x) −∗ K(x))
    iff there exists R with G ⊢ P ∗ R and, for every x, Q(x) ∗ R ⊢ K(x).
```

`prepare` captures the frame in the continuation. `resume` uses the
actual result once. A local cut specializes this construction to a
single result and an unchanged machine. A call additionally needs the
provider's execution proof and must handle every permitted return.

The [fixed field syntax](../crates/alaya-elab/src/math/spatial.rs) is
shared by contracts, loop invariants and local proofs.
[`Formula.holds`](../Svr/Spec/Assertion.lean) states the mathematical
conditions on values. [`View.denote`](../Svr/Logic/Program/View.lean)
also requires the selected cells. SVR proves the cells are available
from the public interface or the current machine guard. A scalar
equation alone cannot justify ownership.

A Rust `bi` module proves entailments polymorphically in the BI.
[Replay](../Svr/Verification/Evidence.lean) checks an imported lemma
against the denotations of the requested assertions. The [transfer
example](../examples/proof-mode/examples/transfer.rs) uses such a lemma
in a loop and in its caller. The [dependency test](../tests/differential/programs/Spatial.lean)
checks that the linked program actually depends on the spatial rules
and the separately compiled client proof.

For a recursive predicate, the [same inspected graph](../Svr/Verification/Assertions/Graph.lean)
yields a [BI demand](../Svr/VC/Spatial.lean) for each row. Reads and
writes require the selected cell. The [execution proof](../Svr/Logic/Program/Assertion.lean)
provides the observed or updated cell to the continuation after the
physical instruction. [Cuts](../Svr/VC/Cuts.lean) quantify over fresh
witnesses at loop entries. A total proof requires a smaller natural rank
on return. The [service loop](../examples/proof-mode/examples/serve.rs)
uses guarded WP with an invariant and no rank.
A [predicate checkpoint](../Svr/Verification/Assertions/Flow.lean)
composes entailments at an unchanged state. Local mathematical proofs
use [the same theorem instantiation](../Svr/Verification/Evidence.lean)
at the exact observations of either kind of row.

## How are executable values stored?

[Radium's operational rules](https://gitlab.mpi-sws.org/lgaeher/refinedrust-dev/-/blob/16087d8b56d59b745c459b4b2583a366f667af9c/theories/refinedrust/radium/lang.v)
guide the [Lean memory operations](../Svr/Semantics/Radium/Memory.lean).
A byte contains data, a fragment of a pointer with its provenance, or
uninitialized storage. [Typed memory operations](../Svr/Semantics/Radium/Typed.lean)
require plain bytes for an integer. All eight pointer fragments must match
in order to retain provenance. Raw pointer decoding can also recover a
numerical address without provenance. A reference additionally excludes null.
The [heap](../Svr/Semantics/Radium/Heap.lean) requires allocation provenance
for every nonempty access. Freeing an allocation invalidates all derived
pointers, including after another allocation reuses its address.

A non-atomic load or store first validates and locks the bytes. It returns
a continuation with the original address, type and operand. The second
step finishes the operation and releases the locks. A competing writer
cannot enter between those steps. [Memory tests](../tests/lean/SvrTest/Radium.lean)
cover conflicting operations, stale aliases and invalid encodings.

[Sequentially consistent read-modify-write](../Svr/Semantics/Atomic.lean)
returns the old integer and writes the replacement in one physical step.
Addition and subtraction wrap at the width of the cell. The same physical
heap and Noel language support [fork and shared invariants](../Svr/Logic/Program/Concurrent.lean).
A persistent handle grants access for one atomic step. The step must return
a complete protected state before the thread continues. Its state index can
describe more than the stored word. The single stack reservation belongs to
the invariant for this primitive protocol.

The [concurrent counter](../tests/lean/SvrTest/Concurrent.lean) uses Noel
adequacy to prove safety and termination for every scheduling choice.
The parent and child increment an even byte by two. The parent's result
is even regardless of ordering. This theorem concerns the shared primitive
and explicit fork at the program boundary.

Each Rust activation reserves a contiguous span of allocation identifiers
at entry. Closing that span retires precisely its stack objects, including
when another thread has already entered. The [heap laws](../Svr/Semantics/Radium/Heap.lean)
prove that disjoint frames survive and that closing commutes. The
[atomic replay](../tests/differential/programs/Atomics.lean) interleaves
two actual calls, checks both return orders and keeps an unrelated byte.
Ordinary sequential contracts still require exclusive ownership of their
fields throughout the call. Concurrent clients must justify interference.

The [two-thread rule](../Svr/Logic/Program/Interleaving.lean) checks
interference after each physical reduction. The invariant relates the
heap and both threads' current expressions. Each thread retains a Noel
ghost fragment for its own expression. The [pool proof](../Svr/Logic/Program/Pool.lean)
indexes reachable states by finite scheduling histories. It covers
every scheduling choice, without putting an encoding requirement on
the expressions. WP needs progress and preservation at every step.
TWP also requires each participant to decrease its own rank whenever
it runs. The [reader and writer proof](../tests/lean/SvrTest/Interleaving.lean)
allows a write between two reads and proves the result in both modes.

A [Rust worker proof](../Svr/Logic/Program/SharedCode.lean) binds this rule
to a compiled image. The first argument is a shared atomic word. The
worker may take additional by-value arguments. A thread can start late,
so the entry proof re-reads the shared argument. Before every instruction
the [verification conditions](../Svr/VC/Interference.lean) allow any word
that satisfies the protocol. The ordinary type, storage, access, arithmetic
and loan checks still apply. The [frame proof](../Svr/Logic/Program/SharedFrame.lean)
preserves private bytes and reserves enough room for both stacks.
`svr_interference` uses kernel-checked equalities for each program point
and its successors. The proof for two increments starts in an empty heap
and covers all schedules, including preemption after a read-modify-write.
A second proof combines a foreground call with the non-returning Rust
worker `tick_forever`. [Finite fragments](../Svr/VC/Interference.lean)
start at the real entry or at a stable loop header. WP may continue
at a cut only after taking a step and re-establishing the header's
storage and permissions. The proof also refutes preservation of the
even-byte invariant by a wrapping subtraction of one.
The fork is explicit in Lean. The worker checker currently handles local
instructions and branches, with no nested calls or heap allocation.

The [compiler adapter](../crates/svr-rustc/src/layout.rs) asks rustc for
sizes, alignments, physical field offsets and enum representations on
supported 64-bit little-endian targets. [Places](../Svr/Semantics/Place.lean)
carry a native location and a Rust type. Pointer values can be stored
and loaded in memory and checked against the live allocation. During
[execution](../Svr/Semantics/State.lean), an indirect access follows the
pointer bytes in the register. Bindings track the correspondence to
logical places. The [pointer tests](../tests/lean/SvrTest/Pointers.lean)
check the independence of the actual address and the observation.

[`Values`](../Svr/Semantics/Scalar.lean) records mathematical observations.
A product has a declaration order for these observations and potentially
a different physical order in memory. The [packed byte interface](../Svr/Semantics/ABI.lean)
transports the observations without Rust padding. The
[layout comparison](../tests/differential/programs/layout.py) checks
generated Rust programs, their results, bytes and frame placement.

For addition, subtraction and multiplication the [machine](../Svr/Semantics/Rvalue.lean)
wraps the result to the destination word. When MIR requests an overflow bit,
the machine writes it alongside the result. A later assert can inspect it.
The [symbolic assignment rule](../Svr/Logic/Derived/Primitive.lean) proves that the
mathematical result fits before using [exact arithmetic](../Svr/Semantics/Radium/Arithmetic.lean)
and a false overflow bit. Release builds keep this proof obligation even when
rustc omits the assert.

The [stack](../Svr/Semantics/Storage.lean) tracks storage availability
separately from initialization. Storage markers clear the appropriate
fields and retire affected references. A MIR move checks exclusive access
and marks its projection uninitialized on each successor. A disjoint
sibling remains accessible. A write restores only its destination. The
[partial move example](../examples/getting-started/examples/partial_move.rs)
passes a component to another function and rebuilds its parent. User
proofs can observe initialized, visible places without consuming them.
The current frame reserves its
objects for the call. Repeated storage lifetimes within that frame do
not each create a fresh allocation identity. A temporary holding a
parent reference can die while its child still addresses live data.
The separate NLL schedule determines when permissions end.

[Semantic types](../Svr/Logic/Types/Basic.lean) associate a refinement with
a vector of bounded words. The words can be projected and concatenated.
A [typed place](../Svr/Logic/Places/Ownership.lean) owns their concrete
fields and the refinement’s extra resources. Both the fixed-field view
and indexed user predicates use this interpretation. `TypedPlace.cell_eq`
proves it consumes exactly the old heap claim. `TypedPlace.focus` splits
a slice element from a continuation that accepts its final value. A
[location](../Svr/Logic/Places/State.lean) can be fully initialized while
an active loan suspends access. A move leaves a hole until a write restores it.

[Typed operands and rvalues](../Svr/Logic/Typing/Operand.lean) supply the
initialization, width and range proofs for a physical store. Assignment,
indexed loads and return delivery all write `TypedValue`s. A
[typed statement](../Svr/Logic/Typing/Statement.lean) connects the fetched
action and its events to the permission ledger. Its preservation theorem
produces a [typed step](../Svr/Logic/Typing/Block.lean). Both statement
calculi compose these steps with `TypedBlock` and consume one observation
stage per step, including jumps with no access events. Both export the
same [typed function judgment](../Svr/Logic/Typing/Function.lean), universally
quantified over the caller's model and stack capacity.

A returned reference carries actual pointer bytes in the output.
[Resumption](../Svr/Semantics/State.lean) checks the address against
candidate places. The [result rule](../Svr/Logic/Typing/Result.lean)
connects the pointer to the selected index used by contracts. Candidates
must have the declared pointee type. Other fields of the owner may have
different types. [Lending a field](../Svr/Logic/MutRef/Field.lean) produces
its resource and a continuation which can restore the containing fields
at the final value. The ordinary [access rules](../Svr/Logic/Program/Access.lean)
perform reads and writes.

An [optional projection](../crates/svr-rustc/src/mir/projections.rs) such as
`Option<&mut T>` carries the null niche or the address of a first field
at offset zero. The [machine](../Svr/Semantics/Call.lean) keeps a separate
register for the lender. A reborrow reserves the whole optional box. The
`Some` constructor transfers that chain to the result. When a call returns,
the caller transfers its own reservation to the destination. Unpacking
checks that the returned address is nonzero and agrees with the root.
Each read and write still needs the matching cell at the requested type.
A returned observation can identify the original cell by a proved equality.

A thin [box](../Svr/Logic/Places/Box.lean) has separate assertions for the
allocation ticket, the addressed payload and the place holding the pointer.
[Pointer observations](../Svr/Semantics/Radium/Handle.lean) retain provenance.
A `CellPath` can denote a slice element, a raw indexed cell, a fixed member,
an allocation ticket or a whole scalar array. [Array ownership](../Svr/Logic/Memory/Buffer.lean)
combines the ticket with all bytes of the block. The prefix has typed
contents and the suffix may contain arbitrary bytes. [Indexed rules](../Svr/Logic/Program/Buffer.lean)
verify the actual address, preserve framed allocations and return the
new prefix in the continuation. The [extractor](../crates/svr-rustc/src/mir/owned.rs)
expands a field take into a borrowed read followed by a clear. The
[graph](../Svr/Rust/CFG.lean) and [decoder](../Svr/Semantics/Step.lean)
check transfer order in both directions and reject a copy or an unchecked
overwrite. [Allocation and drop](../Svr/Logic/Program/Box.lean) for a
non-null scalar box respectively produce and consume its ticket and bytes.
Both boxes and raw arrays use the same [allocation rules](../Svr/Logic/Program/Allocation.lean).
The [layout extractor](../crates/svr-rustc/src/mir/allocation.rs) retains
the original element type and the captured count across copies of
`Layout::array`. Unwrapping checks the byte limit. Allocation fills all
bytes with poison and introduces a fresh ticket. The numeric part of
the pointer determines `is_null()`, independently of provenance.
Deallocation requires the original layout and the entire allocation.
The [machine copy](../Svr/Semantics/Radium/Copy.lean) checks alignment,
bounds and disjointness of both ranges. [Its memory proof](../Svr/Logic/Memory/Copy.lean)
preserves the source and the destination's spare bytes. [The program
rule](../Svr/Logic/Program/Copy.lean) derives disjointness from two
allocation tickets and updates the destination alone.
Returned struct fields are available to postconditions in declaration order.
[Heap effects](../Svr/Logic/Program/Funding.lean) track changes to the live
allocation map and bound address and identity usage independently of WP/TWP.
A [public effect](../Svr/Spec/HeapEffect.lean) gives separate bounds on
growth and fresh allocation identities. Branches take the larger bound
on each dimension. Calls add the two histories and account for retained
stack gaps when reserving space for subsequent allocations. An absent
identity bound cannot justify a later fresh allocation. The caller keeps
its private fields and any unrelated resources.
The [spatial graph](../Svr/Verification/Assertions/Graph.lean) can suggest
a smaller allocation bound from the Rust body. The [row rule](../Svr/VC/Spatial.lean)
requires an independent proof of the byte bound at each allocation.
This estimate does not change the machine instruction or its behavior.

The automated fragment still restricts pointer-containing data, general
pointer arithmetic, allocation and concurrency. The lower-level memory
model supports more operations than the compiler and typed automation.

## Follow a Rust body

1. The [compiler adapter](../crates/svr-rustc/src/extraction.rs)
   discovers selected functions and methods. Every executable definition
   gets an obligation. HIR provides types and [optional contracts](../crates/svr-rustc/src/spec).
   A plain function gets safety obligations and can acquire a
   [checked summary](../Svr/VC/Infer.lean) used by its callers.
2. The [borrow checker callback](../crates/svr-rustc/src/borrowck.rs)
   obtains MIR, the borrow set and region inference context for the same
   definition. The [extractor](../crates/svr-rustc/src/mir.rs) records
   reservations, activations, NLL endpoints and visible initialized places
   at each proof marker. [Proof expressions](../crates/svr-rustc/src/inline.rs)
   have their own table keyed to those points. A physical reservation
   records where the reference was created. [The schedule](../Svr/Logic/Borrow/Schedule.lean)
   recovers its rustc index there. A marker decodes to an ordinary jump.
   [Coverage](../Svr/Spec/Sites.lean) checks both tables against the graph,
   including instructions in unreachable blocks.
3. The [workspace linker](../crates/cargo-alaya/src/link.rs) follows calls by
   rustc definition identity. Each call in the caller's CFG uses a local slot.
   The full `svr/program/28` artifact retains the corresponding definition IDs.
   [Decode](../Svr/Protocol/Input.lean) checks the data format and
   [resolve](../Svr/Link/Resolve.lean) checks which providers fill the slots.
4. A [plan](../Svr/VC/Plan.lean) shares a row only when the control position,
   reference bindings, permissions and initialization facts agree.
   [Inspection](../Svr/VC/Inspect.lean) reads the original operation and its
   events. [Generation](../Svr/Verification/Generate.lean) constructs a checked
   proof of the row from its successors. Back edges introduce hypotheses
   discharged by [guarded coinduction or well-founded induction](../Svr/VC/Loop.lean).
   `Invariant.close` establishes the declared spatial assertion on
   entry and every back edge. `Invariant.expose` makes it available
   to the next iteration. The row rank describes the acyclic part
   of the plan.
5. The [prover](../Svr/Verification/Prove.lean) discharges the entry obligation
   using public contracts, mathematical lemmas and inline evidence.
   [Certification](../Svr/Verification/Certify.lean) combines the checked plan
   and the proof into `CFGCorrect`. [Linking](../Svr/Verification/Link.lean)
   uses one [program table](../Svr/Semantics/Program.lean) and checks
   a `Provides` proof and the actual compiler identity for every slot.
   [Export](../Svr/Verification/Export.lean) installs the results after kernel and
   axiom checks. Cargo publishes staged artifacts only after a successful build.

## Who owns each representation?

| Boundary | Data and checks |
| --- | --- |
| [Extraction](../crates/svr-ir/src/extraction.rs) | An `ExtractionReport` pairs each function with a compiler identity. Calls in `ExtractedBody` contain `DefinitionId` values. Source locations and unsupported obligations stay here. |
| [Linking](../crates/svr-ir/src/linking.rs) | A `LinkedProgram` closes the graph in dependency order. Calls in `LinkedBody` use per-caller `ImportSlot` values. Predicate references become closed definitions and trait applications acquire expected laws. |
| [Submission](../crates/svr-ir/src/wire.rs) | `VerificationInput` borrows the linked program. It contains the selected archives, CFGs, contracts and proof annotations. Each evidence field is initially null. |
| [Replay](../Svr/Protocol.lean) | `Svr.Protocol` reads the input and encodes results. `Svr.Link` resolves the identities and public slots. `Svr.Verification` reconstructs the proof and compares any proposed certificate. |
| [Receipt](../crates/svr-ir/src/certificate.rs) | `VerificationReceipt` reports the checked names, public interfaces, plan rows and optional client proof candidates. Binding it to the complete submission yields a `CertifiedProgram`, from which Cargo can project clients. |

A call can carry rustc's concrete type arguments for an opaque pointee.
[Instantiation](../crates/svr-ir/src/linking/instances.rs) substitutes
nominal parameters only behind fixed-layout thin pointers, including the
types recorded at field accesses and in annotations. It keeps the generic
definition, creates one graph-local identity per used instance and routes
each call through its own typed import. All these bodies go through Lean
checking. A substitution that would need a new payload layout or a new
destructor is rejected.

A record with Rust `Drop` carries a whole-value drop flag in its type.
The [frontend](../crates/svr-rustc/src/mir/owned.rs) records the destructor
selected by rustc on each explicit or implicit drop edge. At replay,
[bindDestroy](../Svr/Semantics/Call.lean) skips a fully moved position.
Otherwise it checks all fields, passes the same locations as `&mut self`
and applies the ordinary call rule. A live record cannot be copied,
overwritten, partially moved or silently retired. The receiver must be
nonempty and aligned. After its callback, the [storage state](../Svr/Semantics/Storage.lean)
records the object and the remaining field destructors in declaration
order. The verifier derives this order from the type and checks every
compiled successor, including nested callbacks and scalar boxes. The
object is retired after the last field. A borrowed destination instead
requires an immediate move of a complete replacement of the same type.
A tuple or plain record has separate checks for each projected receiver.
Moving one field does not suppress its siblings' obligations.

When the signature opts into [both exits](programs/predicates.md#specify-both-exits),
the observation order is exit tag, Rust result, final reference fields.
A unit result occupies no slots. The [frontend](../crates/svr-rustc/src/mir/unwind.rs)
reserves private storage for the tag and any scalar payload. The
[call rule](../Svr/Semantics/Call.lean) validates the dispatch, the
normal copy and the cleanup edge. Exceptional return observes the tag
and zero padding without reading the Rust return place. Only the normal
copy initializes the Rust destination. A non-unwinding callee takes the
ordinary direct return path. The [field contract elaborator](../crates/svr-rustc/src/spec/contract/exit.rs)
generates obligations for each reachable read of `result` in a postcondition.

[Fixed arrays](programs/borrowing.md#fixed-arrays) use the same positions
as products. The decoder checks element stride, size and alignment
against rustc's offsets. The [frontend](../crates/svr-rustc/src/mir/arrays.rs)
splits an indexed operation into one ordinary field operation per
possible index with a fault as the default branch. The original bounds
test remains in the graph. Splitting relocates the original marker,
loan activation and expiration points. A borrow in a selected arm gets
its own reservation, retaining the original region and deadlines. The
ordinary permission replay checks each reachable choice independently.

The [CFG](../crates/svr-ir/src/cfg.rs) can dereference a place. A
[contract](../crates/svr-ir/src/contract.rs) can refer to a mathematical
predicate over slots. A [proof site](../crates/svr-ir/src/annotation.rs)
holds its MIR location, visible places and proof expressions. A `ProofTerm`
can compute `x + 1` over mathematical integers even when `x` is the maximum
value of a Rust word. An executable `Operand` cannot encode this addition.
The CFG must specify an arithmetic instruction and a destination. The
annotation layer also owns the loan schedule. [Client replay](../crates/svr-ir/src/certificate.rs)
binds the complete source and annotations to the public signature, proof
libraries and imported contracts. The instruction stream contains a
zero-argument marker. Its MIR location identifies the script. Changing
a script can affect whether a proof succeeds. The interpreter has no
script parameter.

The mathematical path has a similar boundary. [Source descriptors](../crates/alaya-ir/src/source.rs)
go to the [resolver](../crates/alaya-elab/src/language/resolution.rs).
[Archives](../crates/alaya-ir/src/archive.rs) contain typed books and
optional evidence. The elaborator can assign an explicit proof without
starting a search. An unresolved request can go to a strategy, and the
checker replays the resulting certificate in the selected environment.

## What does a VC mean?

Each [VC row](../Svr/VC/Rules.lean) computes a predicate `need s K`
from the instruction fetched at its program point and the demands of its
successors. It is sufficient for the machine to reach a return satisfying
`K`. A [contract](../Svr/Spec/Contract.lean) describes a public call by
`pre x ∧ ∀ y, post x y → K y`. [Provides.call](../Svr/Logic/Program/Provides.lean)
specializes that continuation to the linked execution's result.

At `proof! { ... }` the [goal](../Svr/VC/Point.lean) is the remaining
condition at that statement under the current path assumptions.
An explicit local proof uses the [module elaborator](../crates/alaya-elab/src/language/inline/theorem.rs).
It abstracts the referenced places over a snapshot and the named prior
facts over evidence parameters. A spatial subproof abstracts over
assertions. SVR resolves each observation and checks the applied theorem
against the exact judgment before it can discharge a cut. These private
modules travel with the client proof and have no standalone Cargo export.
A mathematical assertion of `P` requires `P ∧ (P → rest)`. A spatial
assertion additionally requires a [checkpoint](../Svr/Logic/Program/Checkpoint.lean)
with disjoint fields. An explicit rule must establish the output from
the input on the same footprint. The verifier checks visibility,
initialization and loan permissions for each read. The [machine](../Svr/Semantics/Step.lean)
steps past the marker without reading a proof or changing physical memory.
An [inline call proof](proof-mode.md#frame-a-rust-call) also selects a
view of the call at the end of that block. The verifier resolves the
target and places again at the call. The ordinary precondition, loan
schedule, return rule and all successor demands still apply.

The [soundness theorem](../Svr/VC/Soundness.lean) proves `CFGCorrect` for
the original body. It derives a [provider rule](../Svr/Logic/Program/Provides.lean)
from the statement rules under the assumed public slots. The
[executable interpreter](../Svr/Semantics/Run.lean) distinguishes a return,
a fault and exhaustion of its test budget.

## What do I write?

| Goal | Source |
| --- | --- |
| Verify an ordinary function | [Pure Rust](../examples/getting-started/src/lib.rs) with optional preconditions and postconditions |
| Inspect or prove a local VC | [Inline proofs](../examples/getting-started/examples/inline.rs) using `proof!` |
| Prove a spatial entailment | [Borrow and frame proofs](../examples/proof-mode/src/lib.rs) in a `bi` module |
| Prove a loop over a dynamic chain | [Reversal with user predicates](programs/predicates.md) |
| Borrow, update or consume a closure environment | [Captures](../examples/getting-started/examples/captures.rs) |
| Call a function pointer under a predicate contract | [Three replacements](../examples/proof-mode/examples/replace.rs) |
| Specify a spatial loop invariant | [A transfer loop](../examples/proof-mode/examples/transfer.rs) using `#[alaya::invariant]` and `#[alaya::decreases]` |
| Retain an owned field across a call | [Inline call proofs](../examples/proof-mode/examples/fields.rs) using `apply_spec` |
| Prove mathematical facts | [Proof values](../examples/proofs/src/values.rs) inside `#[alaya::module]` |
| Apply a lemma in executable code | [A client](../examples/search-tree/client/src/lib.rs) with `#[alaya::using(...)]` |
| Specify an escaping mutable reference | [Actual Rust contracts](../examples/borrowing/src) and [returned views](programs/borrowing.md) |
| Describe a trait's mathematical operations | [Shared method contracts](../examples/contracts/src/selectors.rs) and ghost members |
| Supply a solver | [Bounds](../tests/integration/limits/solver/src/lib.rs) proposes evidence for a fixed statement |

## What is shared?

[`alaya`](../crates/alaya) exposes the Rust API. [`alaya-macros`](../crates/alaya-macros)
captures declarations. [`alaya-elab`](../crates/alaya-elab) resolves the
author's syntax, while [`alaya-search`](../crates/alaya-search) proposes
evidence for open goals. Both depend on [`alaya-ir`](../crates/alaya-ir)
for terms, proof programs and the shared protocol.

The [public plugin](../crates/cargo-alaya) selects Cargo units and launches
the [rustc adapter](../crates/svr-rustc). The adapter lowers active Rust
definitions into [typed SVR data](../crates/svr-ir/src). The plugin closes
the call graph and asks the [Lean host](../Checker/Main.lean) to check the
result. Rust [receipts and projections](../crates/svr-ir/src/wire.rs)
carry slot bindings for reuse. Lean independently reconstructs the plan
and checks the current implementation behind each binding.

The [local Cargo alias](../.cargo/config.toml) runs the public plugin.
Projects can supply their own logical environment through
[`Svr.Verify.library`](../Svr/Verify.lean) or `Svr.Verify.libraries`.
The [development runner](../dev/xtask) owns repository commands.
`cargo xtask test-examples` discovers downstream workspaces and checks them
through `cargo alaya`. See the [repository layout](programs/repositories.md)
for the separate tests and benchmarks.

## What has been proved?

For each accepted graph, `.cfg` quantifies over providers that satisfy
its slots. Each linked `.spatial` theorem gives a `FunctionSpec`.
For a predicate family the [`.spatial` statement](../Svr/Verification/Assertions/Certify.lean)
is `Realizes` for every ghost index, memory model and sufficient stack
reservation. `Conditions.Checked.tracedSpec` also names the execution
trace and its discharged lifetime accounts. The [independent replay](../tests/differential/programs/Predicates.lean)
constructs the statement from scratch and checks the resulting dependencies.

On the fixed-field path, for a mutable argument the caller supplies the actual fields. It can keep
ownership of disjoint regions in the same allocation. A
[returned view](../Svr/Logic/MutRef/View.lean) identifies the selected
field before the client's first access. The `.framed` theorem retains
execution evidence. [Noel adequacy](../Svr/Logic/Program/Adequacy.lean)
derives `.safe` for compatible initial heaps. With TWP it also derives
`.total`, including existence of a result. The standalone runner
can construct such a heap from input observations.

On that path the [byte entry point](../Svr/Semantics/ABI.lean) `.runBytes` decodes
exactly one input layout and invokes the same CFG runner as `.run`.
[`.implementsBytes`](../Svr/Logic/Program/Implementation.lean) relates valid byte inputs
to the public contract and proves that the output bytes decode to all
specified result fields, including mutable arguments. Invalid encodings
fault before the first instruction.

The theorem starts at the decoded, typed CFG. Correct extraction from
Rust, rustc's region inference and general unsafe Rust semantics remain
outside it. The automated path verifies a subset of loops. The
[general recursion rules](../Svr/Logic/Program/Recursion.lean) support
[Lean proofs](../tests/lean/SvrTest/Recursion.lean) with input-dependent
stack budgets. Cargo closes [recursive components](../Svr/Link/Recursive.lean)
over direct calls with a bounded input rank. The [rank planner](../Svr/VC/Rank.lean)
samples argument changes and orders calls that preserve a counter by phase.
A function-level `#[decreases]` fixes that member's rank expression. The
checker binds it to the body's receipt and rechecks the bound and all
internal edges when linking. It can infer the other members' ranks.
All sampled and unsampled paths must pass the same check. Each body is checked against
[invocation rules](../Svr/Link/Calls.lean) for the actual reserve available
on entry. An external slot supplies a verified provider. An internal slot
supplies the induction hypothesis restricted to smaller ranks. Independent
clients can then use the public contract without the rank parameter.

[Example index](../examples) · [Test guide](testing.md) · [Repository layout](programs/repositories.md)
