# Escaping mutable references

## Check ordinary Rust

```sh
cargo alaya --manifest-path examples/borrowing/Cargo.toml --lib --deny-unverified
cargo alaya --manifest-path examples/borrowing/Cargo.toml --lib --features raw --deny-unverified
cargo alaya inspect --manifest-path examples/getting-started/Cargo.toml --example inline
```

The [compiler callback](../../crates/svr-rustc/src/borrowck.rs)
runs rustc's normal borrow check. Its consumer obtains MIR, the borrow
set and the corresponding region inference context. A [loan](../../Svr/Spec/Facts.lean)
records compiler indices, reservation, optional activation and NLL end
points. A point identifies a statement or the terminator at
`statements.len()`. End points can occur before the closing brace.

A borrow instruction carries a destination, source and width. The physical
reference keeps its creation point across moves and projections. Only
[permission replay](../../Svr/Logic/Borrow/Schedule.lean) looks up its
compiler loan by that point. `reservation_sound` proves this selects exactly
one fact and returns its correct loan number. [Schedule tests](../../tests/lean/SvrTest/Schedule.lean)
renumber loans and reorder proof scripts with the same executable graph.

[Machine steps](../../Svr/Semantics/Step.lean) emit the operations used
by the current instruction. [Replay](../../Svr/VC/Replay.lean) checks them
against [LifetimeLogic](../../LifetimeLogic/Protocol.lean). A two-phase
reservation permits the parent read needed for `cell.set(cell.value)`.
Activation suspends overlapping parent access. Disjoint siblings can remain
active. An end event may release a parent only after its children end.

Rust's `StorageLive` and `StorageDead` instructions control whether a local
has storage. The [execution state](../../Svr/Semantics/Storage.lean)
checks availability and initialization. The [loan schedule](../../Svr/Logic/Borrow/Schedule.lean)
controls access to a borrowed place. These events need not coincide. For
instance, a temporary holding a parent reference may go out of scope while
a reborrow still refers to a live input. [Storage tests](../../tests/lean/SvrTest/Storage.lean)
check that the child can read, the dead register cannot, and reactivating the
same local cannot restore a stale binding. A storage marker resets the
local within its reserved frame. It does not issue fresh provenance.

The [Noel account stack](../../Svr/Logic/Borrow/Noel.lean) represents
each activation by exclusive ownership of its permission graph. A call
updates the caller's account and allocates a fresh one for the callee.
A return checks the callee's final state and consumes its account.
Resumption checks the transferred pointer bytes and the post-call fields.
[The call rule](../../Svr/Logic/Program/Call.lean) combines these updates
with the continuation of the caller on the same heap.

Inline proofs can read initialized places still in scope and accessible
through the current permissions. A proof marker cannot extend a Rust loan.

## What the client knows

A returned `&mut` selects a scalar subobject of the declared Rust type.
The owner can contain other types. A [public contract](../../Svr/Spec/Public.lean) describes
the owner and selected value at return. The owner can already have changed
inside the function. `old(p.0)` denotes the original first field, `p.0`
the field at return, and `*result` the value at the selected place.
`refers_to(result, p.0)` additionally fixes the place, even when two values
are equal.

[`first`](../../examples/borrowing/src/first.rs) guarantees that it returns
the first field. [`larger_mut`](../../examples/borrowing/src/safe.rs)
preserves both fields and returns a maximal one.

```rust
#[alaya::ensures(p.0 == old(p.0) && p.1 == old(p.1))]
#[alaya::ensures(*result >= p.0 && *result >= p.1)]
pub fn larger_mut(p: &mut (i32, i32)) -> &mut i32 {
    if p.0 > p.1 { &mut p.0 } else { &mut p.1 }
}
```

The [raw implementation](../../examples/borrowing/src/raw.rs) chooses
the other field on a tie. Both satisfy this contract. The
[returned reference rules](../../Svr/Spec/ReturnedView.lean) work for
heterogeneous owners too. The [layout tests](../../tests/differential/programs/layout.py)
check field offsets in native Rust products. The [integration tests](../../tests/regression/verification.py)
use a three-field owner that changes before returning the third field.

The spatial [`.view` theorem](../../Svr/Logic/MutRef/View.lean) supplies a
`SelectedField` at a fixed index. It starts from the contents the callee
actually returned. A client can choose how to use the loan.

* `location` identifies the corresponding typed field. [`Memory.lend`](../../Svr/Logic/MutRef/Field.lean)
  splits the field from the remaining ownership and supplies a restoration
  wand. [`Spatial.read`](../../Svr/Logic/Program/Access.lean) preserves the field.
* `writeRelease` accepts any representable write at the selected index.
* `modifyRelease` first reads the field, uses that value to compute a
  representable replacement, then writes and releases it. The proof
  preserves the caller's frame and identifies the final observation.

The [rules](../../Svr/Logic/MutRef/Rules.lean) preserve every other field.
The [physical checks](../../tests/lean/SvrTest/MutRef.lean) use two disjoint
bytes within a block. They reject closed allocations and unreadable bytes.
The [pointer tests](../../tests/lean/SvrTest/Pointers.lean) check provenance
and independent runtime pointer values.

## Check the concrete provider proofs

Run `cargo alaya build` in both configurations to see the automatic
[client proof reuse](pure.md#reuse-a-client-proof).

```sh
cargo alaya build --manifest-path examples/borrowing/Cargo.toml --lib --locked
cargo alaya build --manifest-path examples/borrowing/Cargo.toml --lib --features raw --locked
```

Each run checks the selected providers and links their actual rustc IDs.
The second run can recheck the two stored client proof terms. No
handwritten list of clients is needed. The independent client manifest
contains their CFGs, loan schedules, scripts, contracts and public slots. The full program
contains the actual callees and link evidence.

`python3 -m tests.integration.borrowing.verify` also runs the concrete Rust tests
and an explicit Lean separate-compilation experiment.

1. [BorrowClients](../../tests/integration/borrowing/proofs/BorrowClients.lean)
   compiles the generated manifest with `#svr_clients`.
2. [SafeProvider](../../tests/integration/borrowing/proofs/SafeProvider.lean)
   and [RawProvider](../../tests/integration/borrowing/proofs/RawProvider.lean)
   use `#svr_link` with the same compiled client. Lean checks equality of
   the client source, including proof scripts, and checks the public slots.
3. [BorrowExperiment](../../tests/integration/borrowing/proofs/BorrowExperiment.lean)
   derives the result and frame theorems from the linked graphs.
   [Controls](../../tests/integration/borrowing/BorrowControls.lean) execute both
   linked images on ties. The script also checks that the client inputs,
   proof data and compiled module retain their bytes and modification times.

## How the proof reaches the Rust code

The [call step](../../Svr/Semantics/Call.lean) binds actual places.
The callee receives the lent addresses in the same heap. On return,
[resumption](../../Svr/Semantics/State.lean) matches actual pointer bytes
to a continuation. The [result proof](../../Svr/Logic/Typing/Result.lean)
connects that value to the field index used in mathematical observations. A returning loan must
carry one [ready chain](../../Svr/Logic/Borrow/Protocol.lean) back to the input
owner. The caller narrows its usable view while retaining the larger
protected footprint. The [execution proof](../../Svr/Logic/Borrow/Execution.lean)
tracks the active permissions alongside the real call stack. Each running
step carries a [proof at that program point](../../Svr/Logic/Borrow/Protocol.lean)
that its live references agree with the frame and permission graph.
The [schedule](../../Svr/Logic/Borrow/Schedule.lean) lives in the proof
of the activation. The runtime CFG has no loan table. An expiry drops
the corresponding permission while the register can still contain its
old address. A later dereference must have a live capability for that
holder and range. A later assignment overwrites the register.
[Regression checks](../../tests/lean/SvrTest/Schedule.lean) run one
body under three proposed schedules. Only the schedule that ends the
loan after the last dereference and before direct access verifies.
When an instruction begins, only loans live on that branch can expire.
Their [observations](../../LifetimeLogic/Realization.lean) read the current
view before the instruction writes. Moving or narrowing a reference leaves
its final value unresolved.

[`increase_max`](../../examples/borrowing/src/client.rs) assumes both
components are below `i32::MAX`. It increments one maximal field, leaving
the other unchanged. The two possible final pairs for `(4, 4)` are
`(4, 5)` and `(5, 4)`. `BorrowExperiment.replacement` derives this common
relational guarantee for legal inputs. `BorrowExperiment.framed` preserves
arbitrary disjoint resources.

## A nested client with two branch joins

[`bump_twice`](../../examples/borrowing/src/scoped.rs) reborrows the
selected field. The child increments it when it is below the limit and
copies the result. After the child ends, the parent performs the same
guarded update. The Rust postcondition covers both choices of field.

If `b(x)` increments only below the limit and `m` is the old maximum,
the result is `b(m)` and the new maximum is `b(b(m))`.
`BorrowExperiment.nested` proves this for both linked images, and
`nested_frame` supplies the frame rule. With input `(4, 4)` and limit
`6`, both implementations return `5`, with final pairs `(4, 6)` and `(6, 4)`.

## Fixed arrays

[The array example](../../examples/getting-started/examples/arrays.rs)
returns a mutable element of `[u16; 2]`. The precondition `i < xs.len()`
proves the bounds check. The postcondition `refers_to(result, xs[i])`
identifies the chosen address even when the two elements are equal.
Its client `replace` uses only that public contract to return the previous
value, update the selected element and preserve the other one.

Array contracts support a literal subscript or a `usize` input parameter.
A guard such as `i >= xs.len() || result == xs[i]` skips the read on
the out-of-bounds path. Evaluating the read before testing the guard
requires the bound on every path. Local `proof!` expressions can name a
field such as `values[0]`. See the [independent checks](../../tests/differential/programs/Arrays.lean).

The current flat representation supports integer and boolean elements
with a known length up to 1024. Each indexed MIR statement and each
atomic predicate use one dynamic index. Borrowed places must be
nonempty. This representation enumerates the elements, so prefer
[slice predicates](predicates.md) for unbounded sequences.

## Shared references

[The shared-reference example](../../examples/getting-started/examples/shared.rs)
passes a tuple to `inspect`, copies and projects its readers, then updates
the tuple after the last read. The contract promises a bound on the
result. The caller also gets preservation of *both* fields from the
signature. The checker adds and proves those equations for every
fixed-field `&T` argument without interior mutability, including function pointer contracts. An
[independent client](../../tests/differential/programs/Shared.lean)
checks them again from the public specification.

Reads may overlap. Writes must avoid every outstanding reader and a
two-phase reservation cannot activate until overlapping readers leave.
The [inclusion rules](../../LifetimeLogic/Inclusion.lean) apply at any
depth. Each child is restricted to its parent's current view. The
[restoration rules](../../Svr/Logic/Places/Borrow.lean) keep the
sibling fields and reconstruct a product with the final child value.

For [shared integer slices](../../examples/proof-mode/examples/shared_slices.rs),
several arguments can refer to one slice. In `read_pair(s, s, i, j)`
both arguments select the same base and length. The caller supplies
the two cells required by the contract. Supplying a single cell twice
would violate separation. Sequential reads can reuse the same cell.
When the shared loans end, `exchange` can write through the original
mutable slice again. [Independent replay](../../tests/differential/programs/SharedSlices.lean)
checks these calls and the untouched cells.

For fixed-field references, the current ABI still requires distinct
fields for different parameters. Returning shared references and
subslice projections require additional rules.

## Atomic integers

[Atomic reads and writes](../../examples/getting-started/examples/atomics.rs)
use shared references to integer atomics up to 64 bits. A contract can
observe the mathematical contents with `cell.model()` and compare them
with `old(cell.model())`. A write through a second reader changes that
observation. A shared atomic argument does not imply value preservation.

`swap`, `fetch_add` and `fetch_sub` return the old integer and update
the cell in one step. Both arithmetic operations wrap at the actual
word width, including for signed types. The
[independent replay](../../tests/differential/programs/Atomics.lean)
derives the modulo equation from the public contract and checks the
compiled program at the wrap boundaries.

The extractor requires a literal `Ordering::SeqCst` and the inherent
operation on the compiler's atomic type. The checker distinguishes these
accesses from both an ordinary dereference and a write through `&T`.
The field contracts in this example require ownership of the cell for
the whole call. Other threads could intervene between two operations
on a concurrently shared cell. The [Noel rules](../../Svr/Logic/Program/Concurrent.lean)
open an invariant for one atomic instruction at a time.

The [two-worker proofs](../../tests/differential/programs/Atomics.lean)
instantiate this invariant with an even byte. `initialized` proves TWP
for two calls to `increment` on an actual allocation. `withService`
proves WP for a foreground call with `tick_forever` running in the
background. The verifier rechecks the compiled instruction and borrow
permissions at each step. The independent Lean replay supplies the fork
and the shared invariant. The same replay rules out `decrement` as a
participant because subtracting one makes the byte odd.

## Scope

The [heap interpretation](../../Svr/Logic/Memory/Interpretation.lean) gives
allocation metadata and disjoint byte regions independent resources.
The [borrow rules](../../LifetimeLogic/Noel/Borrow.lean) can restore
arbitrary assertions. The current automatic interface uses typed fields. The raw fragment permits sealing an exclusive typed
projection and recovering it once. General pointer arithmetic,
arbitrary allocation and concurrency remain outside the fragment.

The proof starts at the normalized CFG and compiler loan facts. The
[extra inspection](../../tests/differential/compiler/driver/src/borrow.rs) run by
`cargo xtask extract` compares the selected MIR in the two configurations.
The [layout and pointer model](../../tests/integration/borrowing/lean/BorrowTest/Borrow/Pointer.lean)
checks additional hypotheses for the pair experiment. Both are separate
from the generic verification rules and from a proof of rustc itself.
