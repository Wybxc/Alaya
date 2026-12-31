# Module map and migration

Use the [root workspace](repositories.md) for both Rust and Lean. Downstream
Lake dependencies use the package name `svr`. The command remains `cargo alaya`.
Rebuild generated program artifacts with `cargo alaya build`. Replay expects
`svr/program/28`. The full program retains the original control flow,
typed loan facts, proof markers, slot bindings and a receipt for each
checked graph. Each procedure records its requested correctness. Each
public interface records the guarantee that clients may use. Regenerate old artifacts from Rust before replay.
Each procedure carries a `loans` table next to `proofs`. The `live` and
`dead` instructions identify a complete MIR local. Its type and layout
determine the affected fields. The instruction
`["arithmetic", destination, op, lhs, rhs, with_overflow]` writes one machine
word and optionally a boolean overflow flag. Supported operators are
`add`, `sub` and `mul`.

Version 28 adds `decreases` to the procedure, its receipt and the client
proof's source key. It is either `null` for inference or a scalar expression
over entry slots for a recursive function. It stays private to the body.
Regenerate clients and linked programs together.

Version 27 encodes both kinds of slice parameters as
`["slice", element, shared]`. The boolean travels with every reborrow,
operation slot and client key. A read-only slice can share a base with
other readers. Rebuild Rust inputs and clients for the new type encoding.

Version 26 adds unwind results for tuples, records and fixed arrays of
plain values. One tag precedes all fields in declaration order. An
exceptional exit pads every result field with zero, preserving the final
borrowed fields after the payload. A spatial `result_field_or_zero`
selects one payload field and must be in range. Rebuild program and
client artifacts together.

Version 25 adds `["array", element, offsets]`. An array records each
physical offset in declaration order. The decoder checks every offset
and the aggregate layout. After an indexed operation splits a block, the
proof and borrow annotations refer to the resulting graph.

Version 24 requires a rebuild of both programs and client artifacts.
In an unwinding function the exit tag precedes the Rust result and the
final reference fields. Earlier extractors could select the tag in place
of the first final field, including in a postcondition on `&mut`.
The version also participates in the client proof key. A scalar unwind
observation has two entries before any final reference fields. The first
is the exit tag. The second is the result, padded with zero on unwind.
An `outcome` call writes its private observations and branches on the tag.
Only the normal branch copies the payload into the Rust destination.

Version 23 represents an atomic integer as `["atomic", kind]` behind a
shared reference. `atomic_load` and `atomic_store` use the holder of a
live shared loan. `atomic_rmw` additionally selects `swap`, `add` or `sub`
and returns the old value. All three instructions denote sequentially
consistent accesses. The old field-preservation guarantee excludes atomic cells.

Version 14 adds a scalar payload layout to a thin box when known. `new_box`
allocates and initializes that payload. `read_member` copies a non-owning
field while `drop` now retires an initialized scalar box. The `allocation`
view describes the exclusive ticket. Public spatial interfaces may carry
`heap_budget`. Its absence preserves the live allocation map. Zero allows
retirement and a positive bound covers additional space and fresh identities.
Both client replay and linking check the bound.

Version 13 adds thin `Box<T>` and `Option<Box<T>>` with a nominal pointee
identity, pointer fragments and an explicit nullability flag. `is_some`
reads the discriminant without copying the owner. A `load_member` of an
owning field must immediately clear its source or lead to a checked
`drop`. An owning `store_member` checks the incoming edge too. `member`
projects a typed cell from a pointer observation and `address_limit` gives
the exclusive bound for such observations. The address and provenance
jointly identify a cell. The checker's physical address space stays 64-bit.

Version 12 puts the fixed field and arithmetic clauses in the last array
of an `assertion` marker. They share the predicate's header, visible
places and loop back edges. Each loop can have at most one measure.

Version 11 distinguishes `["shared", ...]` and `["mut", ...]` in
pointer types and call arguments. For shared copies through an existing
reader, `region` is null. Their end points come from backward liveness of
the register and its copies. The checker requires a shared source and
destination, forbids activation, and checks all end points against the
live graph. Original borrowck loans keep their numeric region.

Version 10 separates `["move", place]` from `["read", place]`. A move
consumes the projected fields, including in branch tests and the arguments
of a call. Proof terms accept only non-consuming reads. Version 9 added
the requested and established correctness guarantees.

Version 8 records the element type and pointer layout of exclusive integer
slices. The argument list carries the scalar lengths. After the fixed lent
fields, each call supplies the data addresses in slice parameter order.
`slice_len`, `load_index` and `store_index` retain the original holder.
Indexing uses the target element size, provenance, current heap and a
checked length. A scalar proof alone cannot discharge an element access.

Earlier versions nested the loan schedule in `body`. The replay key now has named `source`
and `signature` fields. Changing a loan endpoint or a proof invalidates
the old candidate even if every executable instruction stays the same.
Version 7 retained `["borrow", holder, source]` and `["marker"]` and added
[spatial formulas](../../crates/svr-ir/src/contract.rs) to public clauses
and proof sites. The proof table records loop invariants, measures and
local rule applications. A client that uses a BI lemma also depends on
its proof library.

In version 8, an exported predicate application names its module,
definition and observations. A function or loop owns its optional ghost
binders. A `checkpoint!` is an ordered step in a local proof, so it
shares a marker and its visible places with mathematical claims. It
imports the predicate body and each explicitly named rule. Each proof
module used in the program or in a slot must accompany the client when
it is checked independently.

A place includes a local and projections. The type determines the width.
Preserve the [compiler layouts](../../crates/svr-rustc/src/layout.rs),
including native field offsets, alignments and enum representations.
Loan IDs and script indices have been removed from instructions. Each
loan names its `issued` point and each script names its marker. The
[site check](../../Svr/Spec/Sites.lean) rejects duplicates, missing
entries and positions with the wrong kind of instruction. Visible places
reside in the proof table. Client proof nodes encode natural literals
as decimal strings.
A [linked procedure](../../crates/svr-ir/src/linking.rs)
accepts local call slots and resolved predicates. Use
[`Svr.Protocol`](../../Svr/Protocol.lean) to read the exchange format.

| Task | Current entry point |
| --- | --- |
| Check ordinary functions | Run `cargo alaya`. Remove the old function opt-in attribute and use [optional clauses](pure.md) directly. |
| Prove a local VC | Use [`proof!` in executable Rust](pure.md#prove-a-condition-at-a-statement). |
| Define ghost members and associated laws | Put `#[alaya::model]` on the [trait and implementation](models.md). |
| Write proof expressions | Use [Alaya's proof modules](../language.md), supported by [`Alaya.Proof`](../../Alaya/Proof) and [`Alaya.Language`](../../Alaya/Language). |
| Use cut, existential elimination or a proof plan | Import [`Alaya.Logic`](../../Alaya/Logic.lean) or [`Alaya.Proof.Context`](../../Alaya/Proof/Context.lean). |
| Compose contracts | Use [`Satisfies.sequence`](../../Svr/Logic/Program/Spec.lean) for spatial assertions and [`Contract.andThen`](../../Svr/Spec/Contract.lean) for relations. |
| State a spatial assertion | Use [one formula language](../proof-mode.md#use-one-assertion-at-a-contract-a-loop-and-a-statement) for public contracts, [loop attributes](pure.md#loops) and local `proof!` blocks. |
| Prove a spatial goal | Prove a reusable entailment in a [`bi` module](../proof-mode.md#keep-one-resource-while-using-another), apply it in a local assertion or [frame a verified call](../proof-mode.md#frame-a-rust-call). |
| Compute or prove program conditions | Use [`Svr.VC.Rules`](../../Svr/VC/Rules.lean) for CFG rows and [`StmtWP`](../../Svr/Logic/Program/Function.lean) for the derived statement judgment. Noel defines `wp` and `twp`. |
| Reason about permissions | Use [`LifetimeLogic`](../../LifetimeLogic.lean) for the protocol, [`LifetimeLogic.Noel`](../../LifetimeLogic/Noel.lean) for ownership and [`Svr.Logic.Borrow`](../../Svr/Logic/Borrow) for Rust event interpretation. |
| Add a MIR operation | Extend the [extractor](../../crates/svr-rustc/src), [Rust graph](../../Svr/Rust) and [step semantics](../../Svr/Semantics/Step.lean), [VC rules](../../Svr/VC/Rules.lean) and [soundness proof](../../Svr/VC/Soundness.lean). |
| Replay program evidence | Use [`Svr.Verification`](../../Svr/Verification), [`Svr.Verify`](../../Svr/Verify.lean) or the [standard checker](../../Checker/Main.lean). |
| Execute a graph | Start from [`Svr.Semantics`](../../Svr/Semantics.lean) and use [`Image.run`](../../Svr/Semantics/Run.lean) or [`Image.runBytes`](../../Svr/Semantics/ABI.lean). |
| Reuse an automatic client proof | Run [`cargo alaya build`](pure.md#reuse-a-client-proof) and then `cargo alaya check` with the same target directory. |
| Use a returned `&mut` | Unpack the exported `.view` result into an index and a [`SelectedField`](../../Svr/Logic/MutRef/View.lean). Use `location`, `writeRelease` or `modifyRelease`. |
| Prove an ownership or frame rule | Use [`Svr.Logic.Memory`](../../Svr/Logic/Memory) and [`Svr.Logic.Program.Rules`](../../Svr/Logic/Program/Rules.lean). |
| Extend a validation model | Use [the borrowing model](../../tests/integration/borrowing/lean/BorrowTest/Resource) or the [model registry](../../tests/differential/compiler/registry). |
| Link providers to clients | See [`Svr.Link`](../../Svr/Link), the [workspace linker](../../crates/cargo-alaya/src/link.rs) and [limits](../../examples/limits). |

Use `ofFields [a,b,c]` to pass a finite observation to `Image.run`.
`Image` pairs an entry with a [shared program](../../Svr/Semantics/Program.lean).
The physical state is a Radium heap. [Ownership](../../Svr/Logic/Memory/Interpretation.lean)
distinguishes allocation headers and byte ranges. Replace dependencies on
the old arena boundary with [typed specs](../../Svr/Logic/Program/Contract.lean)
or a `FunctionSpec` whose precondition and postcondition are Noel assertions.
The [loop rules](../../Svr/VC/Loop.lean) require invariant preservation.
TWP adds strict decrease. Use `#[alaya::total]` to require the latter.
For a native call lemma use `Satisfies.callPartial` or `Satisfies.callTotal`
according to the established [correctness mode](pure.md#correctness-modes).

The former `Svr.Logic.Symbolic` modules and their `Block`, `Run` and
`wp` definitions have been removed. Write mathematical derivations with
Alaya, express public calls as contracts and use the execution relation
of the program being verified. See [proof obligations](../obligations.md)
for the call rule and its correctness premise.

The lifetime module now exports regions, spans, permission tokens and
views from `LifetimeLogic.Loan`. `Observation` is generic in the name type.
The [pair-specific stack](../../tests/integration/borrowing/lean/BorrowTest/Borrow/Frames.lean)
and its [state-machine rules](../../tests/integration/borrowing/lean/BorrowTest/Borrow/Authority.lean)
belong to the borrowing tests. A custom SVR Noel model needs the physical
heap and lifetime roles. See [`standardModel`](../../Svr/Logic/Program/World.lean)
for the minimal signature.

## Author model

A declaration accepts mathematical inputs followed by evidence. The result
is a proof value. Ordinary Rust-looking bindings and expressions introduce,
transform and return evidence. An existential package can be forwarded
without inventing a witness, or unpacked in a continuation valid for every
result. The [explicit client](../../examples/limits/client/src/direct.rs) passes
proofs directly. Its [search-assisted counterpart](../../examples/limits/client/src/proofs.rs)
uses `auto()` at specific argument positions under the same convention.

The shared [header](../../Alaya/Language/Linking/Interface.lean)
has one list of laws. The producer cannot mark its own proof as an
executable contract. [The verifier](../../tests/integration/limits/lean/LimitTest/Public.lean) chooses the
runtime laws after checking the profile and the exact public declarations.
[Trace checking](../../Svr/Link/Trace.lean) receives this separate list and
compares it with actual calls and the returned operand.

There are no legacy parser modes, compatibility crates or re-export shims.
Inside `#[alaya::module]`, use `proof!` and `exists!` as proof types.
Use `#[logic]` to define predicates, as in [the public API](../../examples/limits/provider/src/verification.rs).
The verifier chooses what those predicates mean. The Rust strategy
`Bounds` may propose certificates. It cannot change the chosen library.

A Rust method contract binds a return value or field to a particular
execution. The [trait front end](../../crates/alaya-macros/src/spec/specification.rs)
selects the ghost member definitions and translates place observations into
mathematical arguments. Alaya elaborates those arguments and definitions
with the same resolver used by proofs. The [driver](compiler.md) supplies
the actual callee and the argument and result checks. The method contract adds no second
calling convention for proof functions.

## Reproducing the boundary

```sh
lake -d examples/laws build laws-proof
cargo build --locked -p alaya -p cargo-alaya
cargo xtask extract
lake -d tests env python3 -m tests.integration.laws.books
```

The staged inputs and pure wire formats use Alaya's names. Execution
receipts retain SVR identifiers because their meaning depends on SVR's
source interpreters. Noel supplies the frame and adequacy rules for every certified Rust graph. Neither Rust
execution semantics nor Noel is needed by Alaya's proof language.
