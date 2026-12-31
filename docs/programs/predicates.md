# Program contracts with user predicates

Suppose a slice contains a linked list. A node holds the index of the
next node. Index zero terminates the chain. The chain can have any finite
length, skip entries and visit indices in any order. Reversal should
preserve every node identity and leave the caller's other cells alone.

Read the [Rust implementation](../../examples/proof-mode/examples/reverse.rs)
and [shared proof module](../../examples/proof-mode/src/chain.rs) together. Check them from the repository root with

```sh
cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example reverse --no-search --deny-unverified
```

The example package selects the [BI interpretation](../modules.md#choose-an-interpretation).
The executable body is ordinary Rust over `&mut [usize]`. Its proof
module supplies the following mathematical vocabulary.

| Input to the predicate | Interpretation |
| --- | --- |
| `at: fn(Int, Int) -> IProp` | An abstract cell assertion. At the program boundary `cells(nodes)` supplies the interpretation of an index and its contents for this particular slice. |
| `n` and `h` | The slice length and head index, observed as mathematical integers. |
| `xs: List<Int>` | The ordered list of node indices. It is a ghost parameter with no argument in the Rust ABI. |

## Define a predicate and state a contract

The recursive predicate has two equations. The empty case requires
`empty(h == 0)`, which means the pure equality **and** the separating
unit. The nonempty case names the index at the head, proves its bounds
and hides the next index under an existential. It combines ownership of
that link with the suffix using separating conjunction. Repeating a node
would require two exclusive copies of the same cell.

Use `#[logic] pub fn` for a definition that the program or another module
will mention. Its archive contains a typed body. The Lean linker checks
the denotation for every instantiation. Private mathematical abbreviations
are expanded in their defining scope. A recursive definition must make
each recursive call on the structural tail.

```rust
#[alaya::spatial(xs)]
#[requires(chain::list(cells(nodes), nodes.len(), head, xs))]
#[ensures(chain::backwards(cells(nodes), nodes.len(), result, xs))]
#[using(chain::start)]
pub fn reverse(nodes: &mut [usize], mut head: usize) -> usize {
    let mut prev = 0;
    #[invariant(|done, todo| chain::split_list(cells(nodes), nodes.len(), prev, head, xs, done, todo))]
    #[decreases(chain::remaining(todo))]
    #[using(chain::advance, chain::finish)]
    while head != 0 {
        let rest = nodes[head];
        nodes[head] = prev;
        prev = head;
        head = rest;
    }
    prev
}
```

The outer attribute reads the contract and loop attributes before
rustc typechecks the function. It introduces `xs` universally. The
parameter type comes from the corresponding argument of `chain::list`.
In the postcondition ordinary parameters refer to their **entry**
observations and `result` to the returned scalar. Write `final_value(pair.1)`
to use a borrowed field as it is returned to the caller. SVR resolves
the input projection at entry and reads the corresponding field after
the return value in the output. A precondition or a by-value argument
cannot use `final_value`. Inside the loop
`head` and `prev` refer to their **current** values. The same original
`xs` remains available throughout.

## Combine a predicate with typed fields

In [mixed.rs](../../examples/proof-mode/examples/mixed.rs) one call replaces a
slice entry, returns its old value and increments a borrowed counter.
`contents::slot(cells(data), i, previous)` accounts for the selected cell.
`own(*count)` selects a field of the fixed Rust calling convention.
`i < data.len()` and `*count < u16::MAX` justify indexing and arithmetic.
The postcondition checks both the new slice entry and the counter against
the same execution. The output observations begin with the result, followed
by the final values of borrowed fields in parameter order.

The fixed field view partitions the existing loans. Naming a by-value
argument or counting one field twice is an error. Pure premises and field
equalities become facts alongside the user predicate. The proof checks the
whole contract, including the signature, on replay. Unselected fields and
unrelated slice entries stay in the frame.

`replace` calls the ordinary helper `advance` on the counter. The helper
requires a bound and promises one increment. Its published contract
lifts to a procedure with no ghost parameters. The caller proves the
bound and keeps the slice cell throughout the call. A kernel-checked
rule uses the helper's entry proof and preserves the suspended fields
and the rest of the heap. This also works for recursive providers.

A local `proof!` can interleave a field assertion, a predicate checkpoint,
a BI entailment and an arithmetic claim. The field assertion exposes
initialized cells at that location. A BI rule must return exactly the
selected footprint, including when the logic allows weakening. The
checker restores the private fields before taking the next machine step.

The same example passes the replacement operation to `twice_by`. Its
`fn` parameter declares a predicate, scalar bounds, a fixed loan and
`#[total]` together. Each call instantiates the ghost argument from the
current cell. The second call uses the counter returned by the first,
and the final result still uses the earlier observation. During a call
SVR protects the other private fields and the caller's separated frame.
On return it checks the addresses and contents of the loans before
installing the result. A client can replay this proof with only the
callback's interface. Linking checks the concrete provider.

## Prove a loop

The [counter example](../../examples/proof-mode/examples/mixed_loop.rs)
uses three `#[invariant(...)]` attributes. One names the current cell
predicate, one relates the borrowed counter to a local variable, and one
bounds the variable. They share one control point, including the initial
test when the loop runs zero times. A scalar `#[decreases(limit - done)]`
uses the same natural-number interpretation as a field-only loop. Alaya
can infer a measure for this example. If you specify one, every back edge
must prove it decreases, even in a partial proof.

The invariant describes two chains with disjoint resources. It relates
their sequences by `reverse(todo) ++ done = reverse(xs)`. Arriving at the
loop requires witnesses for `done` and `todo`. Proving a step starts
with arbitrary witnesses satisfying the invariant. The rank has type
`Nat` and must decrease on each return to the header. For a persistent
service, use an invariant alone. The [service example](../../examples/proof-mode/examples/serve.rs)
restores its slice cell on every iteration and obtains WP. Adding
`#[total]` would require evidence that the loop terminates.

* `start` supplies an empty processed chain and the entire pending chain.
* `advance` learns the model equation, exposes the next link and proves
  the list equation after moving one node. It gives the verifier the
  cell for the read and a continuation that requires the cell containing
  `prev`. A real store must supply that occurrence. The continuation folds
  the processed chain and supplies a strictly shorter pending list.
* `finish` uses the zero head to exclude the nonempty case and rewrites
  the processed sequence to the desired result.

All three are ordinary Alaya theorems. `#[using(...)]` proposes explicit
rules for the indicated proof. The verifier applies them to the
mathematical arguments of the assertion and discharges their premises
where they are used. Every listed rule must contribute. Rules for
different branches can use the same incoming assertion. The author
supplies the choice of mathematical model, its algebra and the proof of
progress. The verifier handles physical layout, access checks, the
unaffected frame and the loop graph.

The [independent replay](../../tests/differential/programs/Predicates.lean)
restates the entire contract in Lean. It also runs the compiled image
on a slice starting inside an allocation. The execution checks illustrate
the statement. The theorem quantifies over all input sequences and
compatible heaps.

## Check facts at a statement

Use `alaya::proof! { checkpoint!(module::predicate(args), module::rule); }`
to establish an assertion at the current point. The rule argument can be
omitted when the resources already match. When a subresource suffices,
the remaining resources stay with the continuation. A checkpoint must
be justified by an entailment. To change a cell, the body must perform
a write or call a function with an appropriate contract.

The same `proof!` block can interleave checkpoints with `let`,
`assert!` and explicit mathematical proofs, just as in a
[field contract](../proof-mode.md#write-a-proof-at-a-rust-statement).
The [independent exchange test](../../tests/differential/programs/predicates.py)
names a bound obtained by reading a cell, checks two separate cell
assertions and reuses the earlier bound with `Int::next_le_of_lt`.
All steps see the same physical snapshot. Each spatial step passes its
conclusion and the remaining frame to the next one. A mathematical fact
can help subsequent automation. Its local name stays in the block.

## Map over a slice with a captured state

[The scan example](../../examples/proof-mode/examples/scan.rs) calls a
generic `FnMut` from right to left. Each call saves its argument in the
environment and returns the previous value. For input `[4, 5, 6]` and
initial state `9` the caller receives `4` and the slice becomes `[5, 6, 9]`.
An empty slice leaves the initial state intact.

The input slice followed by the seed and the return value followed by
the output slice describe one sequence `xs`. At a loop header, `todo`
is the unread prefix in reverse order and `done` is the finished suffix.
The invariant relates them by `reverse(todo) ++ [carry] ++ done == xs`.
The two spatial predicates own disjoint parts of the slice. Opening
the next cell yields a continuation that requires the previous carry.
The callback's postcondition justifies that equality after the write.
The checker keeps the rest of the slice framed and verifies that
`length(todo)` decreases. A total callback lets the verifier infer TWP
for the loop.

The [independent check](../../tests/differential/programs/Scan.lean)
restates the contract and runs the code on subslices with untouched
neighbors. Run `cargo alaya build -m examples/proof-mode/Cargo.toml --example scan --no-search --deny-unverified`
to build the example.

[Mapping into a second slice](../../examples/proof-mode/examples/map_into.rs)
uses `map<T: Copy, U, F: FnMut(T) -> U>` with a shared `&[u16]` input, a mutable `&mut [u32]` output
and the opposite traversal order. The input stays intact. For input
`[4, 5, 6]`, seed `9` and destination `[0, 0, 0, 7]`, the result is `6`
and the destination becomes `[9, 4, 5, 7]`. The caller retains ownership
of the extra destination element.

The cursor owns the unread suffix and a wand. The wand turns the mapped
suffix into the entire mapped sequence. Each iteration must return both
the unchanged input cell and a destination cell containing the previous
carry to obtain the next cursor. Its [independent check](../../tests/differential/programs/MapInto.lean)
restates both recursive relations, verifies the generic client separately
from its provider and checks the return value and neighboring bytes.

An equality such as `carry == seed` in the precondition can determine a
ghost argument that does not appear in the spatial footprint. Inference
follows chains of equalities under `empty`, conjunction and separating
conjunction. The resulting instance still requires a proof of the whole
precondition.

## Call an abstract operation

[Exchange by replacement](../../examples/proof-mode/examples/replace.rs)
uses a safe function pointer with a predicate contract on the parameter.
The contract says which cell it accepts and how its return value is
related to the old contents. Each call puts the unused cell in the
caller frame. The three calls proceed as follows.

| Call | Result | Cell at `x` | Cell at `y` |
| --- | --- | --- | --- |
| On entry | | `a` | `b` |
| Replace `x` by zero | `a` | `0` | `b` |
| Replace `y` by the first result | `b` | `0` | `a` |
| Replace `x` by the second result | `0` | `b` | `a` |

The client can be checked before any provider exists. Linking requires
a verified implementation for each slot. The provider in the example
also guarantees a nonnegative result. A checked refinement uses that
stronger postcondition to establish the promised one. The
[linking tests](../../tests/differential/programs/spatial_calls.py)
replace providers in another package and reject incompatible contracts.

The provider can use different ghost parameters. In the
[projection test](../../tests/differential/programs/Projection.lean)
the operation promises to keep a second cell unchanged. Its ghost pair
contains the two old values in the order `(spare, target)`. The provider
only requires the old value of `target`. The proof instantiates its
contract with the second projection and frames the spare cell across
the call. The test inspects that projection in the final theorem and
executes the linked image on an independent heap.

During inference a provisional choice of one cell can conflict with
a later required cell. In that case the matcher tries another assignment.
It must find a simultaneous assignment for the whole input. An
`empty(condition)` anywhere in a product needs a proof of the condition.
It supplies no new cell. A call with only empty facts can leave the
caller's entire spatial frame intact.

## Reverse an owned chain

The [owned version](../../examples/proof-mode/examples/owned.rs) uses
`Option<Box<Node<T>>>` and exactly the same `chain` module. Run it with

```sh
cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example owned --no-search --deny-unverified
```

Here `cells(head.next)` obtains the *field interpretation* from the type.
It needs no live node at the head. Given a nonzero key, that interpretation
owns the next pointer at the corresponding base plus the field offset.
A key records both the allocation identity and the byte address. Zero
denotes `None`. `address_limit()` is the exclusive upper bound for keys,
including provenance. The bytes in memory still occupy one thin pointer.

We put `next` first in a `#[repr(C)]` record. Its offset is then fixed for
every sized `T`. The procedure can change the links without knowing the
size, contents, copy rules or destructor of the payload. `while let` tests
the discriminant, `Some` moves out the non-null owner and `take` leaves a
checked `None` before the next assignment. The length of the untouched
suffix decreases. The [independent check](../../tests/differential/programs/Owned.lean)
attaches a separate allocation ticket and typed payload to each node,
then reorders those assertions by the same permutation as the links.
An unrelated allocation remains framed. A stale pointer to a reused
address cannot access the new node.

## Restore a borrowed list

The [first_mut example](../../examples/proof-mode/examples/first_mut.rs)
puts the payload first in a `#[repr(C)]` node. A generic function returns
`Option<&mut T>`. Its contract tells the caller that both the returned
pointer and the final root equal the original root. That observation
alone grants no access to a cell.

```sh
cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --example first_mut --no-search --deny-unverified
```

The caller `update` owns a list of `u16` values. With an empty list it
returns zero. Otherwise `present` exposes the head cell and a wand. The
wand keeps the link and tail and requires the head cell at its new value.
The client reads the old value, writes the replacement and returns the
old value. Submitting the old cell to the wand would require proof that
its contents equal the replacement. A borrow deadline supplies no such
proof.

The [independent check](../../tests/differential/programs/FirstMut.lean)
replays the client before linking the implementation. It states the
postcondition by cases on the original sequence and checks physical
addresses, all links and an unrelated allocation. This projection currently
requires a single exclusive lender and a field at byte zero with no packed
layout. Scalar reads and writes use the concrete field type.

## Allocate and release a box

The [boxes example](../../examples/proof-mode/examples/boxes.rs) verifies a
factory, a consuming read, a client and two simultaneous allocations.
Run it from the repository with
`cargo alaya build -m examples/proof-mode/Cargo.toml --example boxes --no-search --deny-unverified`.

With no named predicate, integer and boolean boxes transfer one ticket
and the matching typed bytes each. The proof quantifies over each input
value and provides a witness for each output value. Calling the function
introduces fresh, arbitrary output values while retaining the caller's
other resources. Tuples and structs transfer one occurrence per owned
field. A partial move removes just that field. Automatic drop visits the
remaining owners in declaration order. For `Option<Box<u32>>` the
empty branch carries `emp` and performs no release. The occupied
branch carries the same two claims as a non-null box. Ordinary `requires` and `ensures` clauses can further
constrain the scalar observations. A named predicate supplies the whole
spatial footprint, so a client can rely on a specific payload relation.

For an integer or boolean `Box`, `allocation(result)` denotes a function
from a pointer observation and zero to the exclusive allocation ticket.
`cells(*result)` denotes the typed bytes at that address. A returned
`Box<u32>` containing `x` passes both to the caller with
`memory::owner(allocation(result), cells(*result), result, x)`.
Reading requires the typed bytes. An implicit drop or `drop(b)` needs both
parts. After release even an identical numerical address cannot authorize
a second read with the old pointer.

The published heap budget includes padding and any space skipped when
the allocator places a new object above a live stack frame. The proof
requires enough address space and fresh identities on entry. The same
bound applies to WP and TWP. The separate `allocation_bound` covers
new identities, including stack objects and blocks already retired on
return. SVR derives this bound along acyclic spatial paths. In
`successive` the second factory call uses the remaining budget while
the first owner stays in the frame. When a callee has no identity bound,
the caller can still read, write and release, but a later allocation
requires a stronger callee guarantee.

## Access an initialized raw buffer

In the [buffer example](../../examples/proof-mode/examples/buffer.rs),
`cells(p)` for `p: *mut u16` supplies a ternary predicate `at(p, i, x)`.
Its arguments are the pointer observation (including provenance), the
element index and the stored mathematical value. A raw pointer may be
copied. The predicate is still exclusive and a copy of the address
grants no permission to read or write. A raw register originating from
a reference still has to pass through borrow recovery.

`replace_at` reads through a copy and writes through the original
pointer. `replace` uses that public contract, preserves the neighboring
cell and checks the returned base, length and capacity of `Buffer<u16>`.
The [independent replay](../../tests/differential/programs/Buffer.lean)
also exercises uninitialized bytes, an out-of-bounds location and a
pointer with the wrong provenance.

The supported offset is `wrapping_add` in a local used for dereferencing.
Its temporary stores the original pointer and the offset. A successful
access requires a nonnegative displacement below the signed address
limit and a matching cell at the unwrapped address in the same allocation.
The proof covers direct dereferences and the inherent `read` and `write`
methods for scalar elements. Forming an escaping computed pointer, a cast
from an integer or an unchecked `add` is outside this fragment. Both
`unsafe fn` and `unsafe` blocks must discharge the same access obligations.

## Own a partially initialized allocation

In [mini_vec.rs](../../examples/proof-mode/examples/mini_vec.rs), `buffer(b.ptr)`
passes a predicate of type `fn(Int, Int, List<Int>) -> IProp`. Applying
it as `block(p, c, xs)` owns a nonempty allocation for `c` elements, its
deallocation ticket and an initialized prefix with values `xs`. A copy of
`p` carries the same provenance. It grants no additional ownership.

A push at `i` needs `i == ofNat(length(xs))` and `i < c`. It returns
`block(p, c, append(xs, cons(x, nil())))`. To read or replace an existing
element, expose its position as `append(before, cons(x, after))` and prove
`i == ofNat(length(before))`. A read can retain the sequence or forget
the suffix starting at the selected element. Popping the last value only
changes the logical prefix. The spare bytes still belong to the allocation.

[Independent replay](../../tests/differential/programs/MiniVec.lean) checks
the contracts, the two calls in `push_pop` and the remaining bytes. The
caller proof is checked against just the public contracts of `push` and `pop`.

`with_capacity(n)` uses `Layout::array::<u16>(n).unwrap()`. The size
check must follow from the precondition. Allocation requires a positive
count and enough address space and fresh identities. Under this assumption
it returns a non-null pointer with no initialized elements. Out-of-memory
behavior is outside this contract. The postcondition can refer directly
to `result.ptr`, `result.len` and `result.cap`. A raw pointer cast preserves
the address and provenance without granting access at a different type.
The vector's `Drop::drop` consumes the exact layout and allocation ticket
with all bytes. `destroy` calls `drop(b)` explicitly. In `round_trip` rustc
inserts the call when the local goes out of scope. Both use the same checked
public destructor contract. Replay checks that no allocation remains and
that a wrong capacity and a second free both fault.

The Rust definition remains generic over `T: Copy`. The attribute
`#[alaya::specialize(T = u16)]` limits verification of the generic operations
and destructor to the scalar layout in the contract. Calls at a different
type need their own checked instance. After a custom destructor returns,
SVR checks that every owned field is destroyed in declaration order.
A replacement can be installed once this finishes. After a move, the old
position has no initialized value to destroy. A tuple or ordinary
structure can hold several such records. In `discard_batch` an early
move may consume one vector before the call. The remaining fields are
released on either exit. In `disconnect` the outer `Channel::drop` first
marks the channel closed. The two nested vectors then release their
allocations. In both cases the replay checks a third, unrelated cell.

For dynamic arrays SVR tries counts suggested by integer literals and
comparisons such as `assert!(n <= 65536)`. Each allocation must prove
that its actual byte length fits the proposed reservation. If this
fails the checker retries with the full layout limit. Two unrestricted
reservations of this size cannot coexist on the 64-bit machine. SVR
rejects a public heap budget that cannot fit even on the empty heap.

`grow` needs `len == ofNat(length(xs))` and `len <= cap < n`, with `n`
inside the layout limit. Its call to `with_capacity` supplies an empty
buffer and a fresh allocation ticket. The two tickets prove that
`std::ptr::copy_nonoverlapping` has disjoint source and destination
regions. The checked count equals the length of the initialized prefix,
including when the vector is empty. The caller retains both tickets and
the contents of the source until `*b = new` drops the old value. The
assignment must be the only immediate continuation of the successful
in-place drop, and must move an initialized replacement of the same type.
The new buffer owns the same sequence and an uninitialized suffix.
The current rule handles full prefixes copied into a separate empty
allocation of the same scalar type.

An interior pointer `q` can be used at index zero if the allocation
still belongs to the caller. For example, given a `u16` sequence
`append(before, cons(x, after))` at `p`, prove the exact equality
`q == p + ofNat(length(before)) * 2`. The bound on the original block
ensures the byte offset stays within that allocation and leaves its
identity unchanged. After a store the prefix and tail are still owned at
`p`. A numerical equality alone grants no access.

`get_mut` takes an opaque initialized prefix. It returns `None` past
the end and the address `p + i * 2` for an in-bounds `u16`. Creating a
reference requires a live initialized slot even when no load follows in
the source. The loan keeps the entire lender unavailable until the
returned reference expires. Its physical pointer still identifies just
one element. `replace_at` gives a decomposition of the same prefix and
uses the public contract of `get_mut` to prove the old value, replacement,
unchanged surrounding elements and restored record fields.

This projection currently supports a thin `Option<&mut T>`, one mutable
record lender and a mutable raw pointer to a plain scalar. SVR checks
the compiler's reborrow site, the lifetime of the lender and the buffer
assertion separately. It does not infer that an arbitrary raw pointer
belongs to a record from its Rust lifetime.

## Specify both exits

In [mini_vec.rs](../../examples/proof-mode/examples/mini_vec.rs),
`require_present` checks the length with `assert!`. Its spatial
postcondition `sequence::measured(n, unwound(), result_or_zero())` specifies
both the exit and the length. The integer `unwound()` is 0 for a normal
return and 1 when unwinding continues out of the function. For a scalar
return, `result_or_zero()` passes the normal value or a zero on the
exceptional exit to the predicate. For a returned tuple or record,
`result_or_zero(result.1)` or `result_or_zero(result.count)` selects
one scalar field. Check the tag to distinguish a normal
zero from an exceptional exit. The exceptional path leaves the Rust
destination untouched. Ordinary field contracts also accept
`unwound()` in postconditions. An expression such as `*x` denotes the
final referent on the selected exit, and `old(*x)` denotes its value at
entry. Neither a precondition nor `old(...)` can read the exit tag.

Both `require_present` and its caller `discard_checked` explicitly opt in
with `#[alaya::may_unwind]`. When the length is zero the caller follows
rustc's cleanup edge. Its vector must still be destroyed with the original
layout. A nonempty vector takes the normal edge with the same obligation.
The caller's `#[alaya::total]` requires termination on either path.
[Independent replay](../../tests/differential/programs/MiniVec.lean)
checks the exit tag, the returned length and physical deallocation.

Under `panic=unwind` the rule supports unit, integers, booleans and
aggregates of these types without destructors. It covers plain assertion
failures, `panic!()`, literal messages, ordinary calls and non-unwinding
destructor bodies. A literal is accepted only when the compiler's format
constructor feeds the panic directly. A caller
cannot ignore a callee's exceptional exit. Aborting, a second panic
during cleanup, invalid memory accesses and failed arithmetic safety
checks are still rejected on reachable paths. Panic hooks and payloads
are outside the modeled execution.

## Current boundary

The general Lean specification accepts assertions on the input and
return resources. The Rust interface currently specializes it to scalar
observations, borrowed fields, shared and mutable integer slices, scalar raw buffers and thin owned pointers.
It handles indexed accesses, whole-slice arguments and the [length query](../../examples/getting-started/examples/shared.rs).
SVR checks the temporary reborrow and reads only the descriptor.
[Read-only arguments](../../examples/proof-mode/examples/shared_slices.rs)
can share a base. Passing a descriptor twice preserves the requirement
to supply every cell in the callee's precondition. SVR infers ghost types from
exported definitions. The caller must provide enough spatial information
to infer each ghost. For operation refinement the index map must depend
only on the promised ghost parameters and work for all actual inputs.
Imported predicates may combine fixed field loans and indexed cells.
The owned example moves previously allocated nodes. Dropping a nonempty
chain requires further execution rules. An owned scalar box can move
into a [consuming closure](../../examples/getting-started/examples/captures.rs).

For ordinary mutable fields use [field assertions](../proof-mode.md#use-one-assertion-at-a-contract-a-loop-and-a-statement).
For numeric contracts and functions with no written specification see
[automatic verification](pure.md). All routes keep Rust execution in SVR
and check mathematical evidence in Alaya.
