# How SVR verifies Rust

[Self-verified Rust](../Svr.lean) (SVR) verifies a function against the
control-flow graph (CFG) extracted from rustc. [Alaya](../Alaya) supplies
the proof language. [LifetimeLogic](../LifetimeLogic) defines legal loan
transitions. The three libraries have separate build targets.

## What depends on what?

| Module | Responsibility |
| --- | --- |
| [`Alaya.Language`](../Alaya/Language) | Check mathematical proof expressions, rule permissions, definitions and evidence under a selected interpretation. |
| [`LifetimeLogic`](../LifetimeLogic.lean) | Define permission states, protocol steps, suspension, restoration and observations of released loans. |
| [`Svr.Rust`](../Svr/Rust/CFG.lean) | Represent typed places, statements, basic blocks, calls and program points. |
| [`Svr.Semantics`](../Svr/Semantics) | Execute the CFG on stores, references and a call stack. Emit events as part of each step. |
| [`Svr.Spec`](../Svr/Spec) | Define mathematical predicates, public contracts, returned views and proof inputs, including [borrow facts](../Svr/Spec/Facts.lean). |
| [`Svr.Link`](../Svr/Link/Provides.lean) | State what a provider must prove and what a client may assume at each import slot. |
| [`Svr.Logic`](../Svr/Logic) | Connect machine steps to permissions, ownership, total weakest preconditions and adequacy. |
| [`Svr.VC`](../Svr/VC) | Build and check obligations for program points, including all normal successors. |
| [`Svr.Protocol`](../Svr/Protocol) | Decode compiler data, certificates and reuse proposals. Encode receipts for the driver. |
| [`Svr.Verification`](../Svr/Verification) | Check proof inputs, certify the original graph, bind providers and export theorems. |
| [`Svr.Verify`](../Svr/Verify.lean) | Run proof and program checks with the host's selected Lean modules and basis. |

The execution machine imports Rust syntax and the Lean libraries it needs
for data and computation. It can run a faulty program independently of a
proof search or a permission check. Alaya's [logical rules](../Alaya/Logic.lean)
work independently of executable blocks, Rust types and the borrow checker.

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
  on an exclusive permission graph. [Replay soundness](../LifetimeLogic/Soundness.lean)
  connects executable checks to these rules. [Realization](../LifetimeLogic/Realization.lean)
  relates the graph to cells and records the values read at release.
  The separate [Observation](../LifetimeLogic/Observation.lean) abstraction
  quantifies over all legal completions and needs an actual completion to
  resolve a claim. A returned reference can still be written before release.
* [LifetimeLogic.Noel](../LifetimeLogic/Noel.lean) uses a named Noel heap
  cell to hold the permission graph and generation of each activation.
  [The stack rules](../Svr/Logic/Borrow/Noel.lean) follow the checked
  transitions and the values observed at expiration. A separate
  [heap role](../Svr/Logic/Program/World.lean) describes physical bytes,
  writeback and [returned views](programs/borrowing.md). It keeps the
  owner locked until release.

The proved connection here is between SVR executions and the concrete
permission protocol. General borrowing of arbitrary assertions, the pinned
borrow rules and a correspondence theorem with RefinedRust are outside
these results. Such rules would need a separate interpretation of the
lender's obligation and proofs that access, reborrowing and release preserve it.

## How is the logic organized?

The division between [Radium](https://gitlab.mpi-sws.org/lgaeher/refinedrust-dev/-/tree/16087d8b56d59b745c459b4b2583a366f667af9c/theories/refinedrust/radium)
and [Rust typing](https://gitlab.mpi-sws.org/lgaeher/refinedrust-dev/-/tree/16087d8b56d59b745c459b4b2583a366f667af9c/theories/refinedrust/rust_typing)
inspired the separation of the machine, its logic and rules for individual
Rust types. SVR uses Noel and Lean for these layers.

| Module | Responsibility |
| --- | --- |
| [Semantics.Radium](../Svr/Semantics/Radium.lean) | Describe scalar layouts, bytes, pointer provenance, locks and allocation history independently of the Rust CFG and the logic. |
| [Semantics.Boundary](../Svr/Semantics/Boundary.lean) | Outer calls publish owner fields. A returned reference permits reads and writes until release. The relation is parameterized by heap lookup and update. |
| [Logic.Program.Language](../Svr/Logic/Program/Language.lean) | Instantiate the transition system with a finite map and prove the value laws required by Noel. |
| [Logic.Program.World](../Svr/Logic/Program/World.lean) | Combine the physical heap and the lifetime authority in one Noel ghost signature. |
| [Logic.Program.Lifting](../Svr/Logic/Program/Lifting.lean) and [Adequacy](../Svr/Logic/Program/Adequacy.lean) | Derive weakest preconditions, framing and total execution with a compatible initial heap. |
| [Logic.Primitive](../Svr/Logic/Primitive.lean) | Connect a machine instruction to its mathematical result under a proved range condition. |
| [Logic.Borrow](../Svr/Logic/Borrow.lean) | Match the permission stack to actual execution and derive Noel updates for local steps, calls, returns and resume steps. |
| [Logic.MutRef](../Svr/Logic/MutRef.lean) | Derive read, write and release rules for the selected field of a returned mutable reference. |
| [VC.Rules](../Svr/VC/Rules.lean) and [VC.Soundness](../Svr/VC/Soundness.lean) | Generate conditions directly from fetched instructions and prove they suffice for an audited execution. |

Both a plain function and a function with mutable arguments use the same
machine and the same framing theorem. `liftAudited` consumes a physical step
and its authorization together. It allocates a fresh permission account
on entry, frames the caller's account during a call and discharges the
callee's account on return. For a plain interface the boundary owns no
external heap cells. The proof of `pureFrame` specializes the general rule.
The [pure](../tests/differential/programs/Inline.lean) and
[borrowed](../tests/integration/borrowing/proofs/SafeProvider.lean) proof
audits check that generated theorems depend on this same derivation.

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

The [normalized ABI](../Svr/Semantics/Representation.lean) chooses an
8-, 16-, 32-, 64- or 128-bit word for each scalar range and uses
little-endian order. [Assignment, call and return](../Svr/Semantics/Step.lean)
evaluate operands against the old store and reconstruct the destination
values from bytes. The [VC proof](../Svr/VC/Soundness.lean) uses the
round-trip theorem for each instruction. Range checks in the proof suffice
to show the physical reads succeed, including for a callee selected at link time.

For addition, subtraction and multiplication the [machine](../Svr/Semantics/Rvalue.lean)
wraps the result to the destination word. When MIR requests an overflow bit,
the machine writes it alongside the result. A later assert can inspect it.
The [symbolic assignment rule](../Svr/Logic/Primitive.lean) proves that the
mathematical result fits before using [exact arithmetic](../Svr/Semantics/Radium/Arithmetic.lean)
and a false overflow bit. Release builds keep this proof obligation even when
rustc omits the assert.

The [stack](../Svr/Semantics/Storage.lean) tracks which locals are allocated
and which fields have been initialized. A fresh allocation has no initialized
fields. Freeing storage invalidates references into it. Freeing a pointer
register prevents the program from using that register, while an existing
reborrow can continue to refer to the original allocation. Ordinary reads
and proof expressions both go through the same [place lookup](../Svr/Semantics/Call.lean).
The NLL schedule affects the separate permission proof.

The [boundary](../Svr/Semantics/Boundary.lean) packs mutable fields into
byte cells. A returned mutable reference designates one field in
a homogeneous array. [Reading](../Svr/Logic/MutRef/Rules.lean) loads the selected
word and preserves the loan. The client may choose a write based on that
value. A write changes exactly that word. Release reads the complete owner and publishes the
value actually stored in the selected field. The [array proofs](../Svr/Semantics/Radium/Array.lean)
relate those operations to list lookup and update in the client contract.

The model fixes 64-bit pointers. The compiler adapter flattens tuples and
exports ranges, so these offsets describe SVR's normalized fields. Native
Rust layout, arbitrary pointer arithmetic in source programs and a
concurrent scheduler are outside the current CFG translation. The Noel
world owns whole allocations by key and generation. It uses the same byte
operations as the finite allocation model.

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
   The full `svr/program/5` artifact retains the corresponding definition IDs.
   [Decode](../Svr/Protocol/Input.lean) checks the data format and
   [resolve](../Svr/Link/Resolve.lean) checks which providers fill the slots.
4. A [plan](../Svr/VC/Plan.lean) shares a row only when the control position,
   reference bindings, permissions and initialization facts agree.
   [Inspection](../Svr/VC/Inspect.lean) reads the original operation and its
   events. [Generation](../Svr/Verification/Generate.lean) constructs a checked
   proof of the row from earlier successors. Decreasing ranks exclude cycles.
5. The [prover](../Svr/Verification/Prove.lean) discharges the entry obligation
   using public contracts, mathematical lemmas and inline evidence.
   [Certification](../Svr/Verification/Certify.lean) combines the checked plan
   and the proof into `CFGCorrect`. [Linking](../Svr/Verification/Link.lean)
   requires a `Provides` proof and the actual compiler identity for every slot.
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

The [CFG](../crates/svr-ir/src/cfg.rs) can dereference a place. A
[contract](../crates/svr-ir/src/contract.rs) can refer to a mathematical
predicate over slots. A [proof site](../crates/svr-ir/src/annotation.rs)
holds its MIR location, visible places and proof expressions. A `ProofTerm`
can compute `x + 1` over mathematical integers even when `x` is the maximum
value of a Rust word. An executable `Operand` cannot encode this addition.
The CFG must specify an arithmetic instruction and a destination. The
annotation layer also owns the loan schedule. [Client replay](../crates/svr-ir/src/certificate.rs)
binds the complete source and annotations to the public signature, proof
libraries and imported contracts. The only
reference to this table in the executable instruction stream is a marker
index. Changing a script can affect whether a proof succeeds. The
interpreter has no script parameter.

The mathematical path has a similar boundary. [Source descriptors](../crates/alaya-ir/src/source.rs)
go to the [resolver](../crates/alaya-elab/src/language/resolution.rs).
[Archives](../crates/alaya-ir/src/archive.rs) contain typed books and
optional evidence. The elaborator can assign an explicit proof without
starting a search. An unresolved request can go to a strategy, and the
checker replays the resulting certificate in the selected environment.

## What does a VC mean?

Each [VC row](../Svr/VC/Rules.lean) computes a predicate `demand s K`
from the instruction fetched at its program point and the demands of its
successors. It is sufficient for the machine to reach a return satisfying
`K`. A [contract](../Svr/Spec/Contract.lean) describes a public call by
`pre x ∧ ∀ y, post x y → K y`. [Provides.call](../Svr/Link/Provides.lean)
specializes that continuation to the linked execution's result.

At `proof! { ... }` the [goal](../Svr/VC/Point.lean) is the remaining
condition at that statement under the current path assumptions.
An assertion of `P` requires `P ∧ (P → rest)`. The verifier checks visibility,
initialization and loan permissions for each read. The [machine](../Svr/Semantics/Step.lean)
steps past the marker without reading a proof or changing the store.

The [soundness theorem](../Svr/VC/Soundness.lean) proves `CFGCorrect` for
the original body. It uses the checked successors to establish progress and
termination of the deterministic machine with each provider linked. The
[executable interpreter](../Svr/Semantics/Run.lean) distinguishes a return,
a fault and exhaustion of its test budget.

## What do I write?

| Goal | Source |
| --- | --- |
| Verify an ordinary function | [Pure Rust](../examples/getting-started/src/lib.rs) with optional preconditions and postconditions |
| Inspect or prove a local VC | [Inline proofs](../examples/getting-started/examples/inline.rs) using `proof!` |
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
for the separate tests, experiments and benchmarks.

## What has been proved?

For each accepted graph, `.cfg` quantifies over providers that satisfy
its slots. The linked `.framed` theorem preserves an arbitrary external
resource frame in [Noel](../Svr/Logic/Program/Lifting.lean). For a pure interface
`pureFrame` exposes just the mathematical postcondition and the original
frame. For mutable arguments the physical heap owns the entire allocation.
A [returned view](../Svr/Logic/MutRef/View.lean) fixes the selected index before
the client's first access. The [adequacy proof](../Svr/Logic/Program/Adequacy.lean)
constructs an initial world and derives `.total` from `.framed`.

The [byte entry point](../Svr/Semantics/ABI.lean) `.runBytes` decodes
exactly one input layout and invokes the same CFG runner as `.run`.
[`.implementsBytes`](../Svr/Link/Provides.lean) relates valid byte inputs
to the public contract and proves that the output bytes decode to all
specified result fields, including mutable arguments. Invalid encodings
fault before the first instruction.

The theorem starts at the normalized, finite CFG. Correct extraction from
Rust, rustc's region inference and general unsafe Rust semantics remain
outside it. Cyclic CFGs and recursive calls are rejected on this path.
The recursive [simplifier](programs/runtime.md) and [substitution visitor](programs/substitution.md)
have separate source-linked ownership proofs. Their results are reported
separately from ordinary Rust function coverage.

[Example index](../examples) · [Test guide](testing.md) · [Repository layout](programs/repositories.md)
