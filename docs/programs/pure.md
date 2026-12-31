# Verify a Rust function

Run `cargo alaya --lib` in a [Cargo project](../compiler.md#a-separate-cargo-target).
An ordinary Rust library needs no verification attributes and no Alaya dependency.

```rust
pub fn one() -> u8 { 1 }
pub fn two() -> u8 { one() + 1 }
```

The checker verifies both bodies. Without clauses, input bounds come
from the machine types. SVR checks arithmetic, assertions, calls, permissions
and normal return. It also proposes [bounded symbolic summaries](../../Svr/VC/Infer.lean),
such as `one() == 1`. The same kernel check must establish each candidate
before a caller can rely on it. The verifier never infers a stronger
precondition to mask a failing operation.

## Prove a condition at a statement

Add the [`alaya` dependency](../compiler.md#a-separate-cargo-target) for
inline scripts and optional clauses. The [inline example](../../examples/getting-started/examples/inline.rs)
contains the following function.

```rust
use alaya::proof;

pub fn cut(x: u8) -> u8 {
    let y = x;
    if y < 255 {
        proof! {
            let h: proof!(y < 255) = auto();
            assert!(y + 1 <= 255, Int::next_le_of_lt(y, 255, h));
            auto()
        }
        y + 1
    } else {
        y
    }
}
```

- `proof! { _ }` reports the open verification condition at the macro
  invocation and fails the check. The context includes the branch test.
- `proof! { auto() }` asks Lean to discharge the verification condition for the continuation
  under the current branch assumptions. Here that includes the range of `y + 1`.
- `proof!(y < 255, { auto() });` proves a local assertion. The rest of
  the function must still verify. The block form can name such facts and
  apply an authorized monomorphic rule to integer operands and earlier
  premises. `auto()` can also solve an individual arithmetic premise.

These statements are proof-language syntax. SVR resolves names in the
marker’s MIR scope. For each field, rustc’s move data identifies the
closest tracked place and whether it could be uninitialized. Lean checks
reads against this list of available places and the active loans. A
boolean claim can mention integers, booleans, field projections and
dereferences. A proof cannot write program state or create a loan.
It does not count as a runtime use for Rust's unused-variable lint or
extend a borrow. The [execution step](../../Svr/Semantics/Step.lean) skips the marker.

A [spatial assertion](../proof-mode.md#use-one-assertion-at-a-contract-a-loop-and-a-statement)
can combine ownership and arithmetic. For example,
`proof!(sep(own(pair.0), points_to(pair.1, 1)), auto());` requires
both fields to be available and the second to hold `1`.

For a call that borrows a field, a block can also end in
[`resources`, `apply_spec` and `frame`](../proof-mode.md#frame-a-rust-call).
The [field example](../../examples/proof-mode/examples/fields.rs)
combines a mathematical assertion with a proof that a neighboring
field is preserved. The function needs no special verification attribute.

## State a contract

The default API features include `spec`. Put any combination of
`#[alaya::requires]`, `#[alaya::ensures]` and `#[alaya::using]` directly
on the function. Multiple requirements and guarantees are conjoined.
The clause attributes currently accept safe, monomorphic free functions
with plain parameter names. SVR also discovers methods with a `self`
receiver without these attributes. See [trait models](models.md#associated-laws)
for shared method laws.

```rust
#[alaya::ensures(result >= a)]
#[alaya::ensures(result >= b)]
#[alaya::ensures(result == a || result == b)]
pub fn maximum(a: i32, b: i32) -> i32 {
    if a >= b { a } else { b }
}
```

Run `cargo alaya`. The command reads the current Rust implementation
and verifies all three clauses for every pair of `i32` values. Change the
second return to `a` and run it again. The second postcondition fails when
`a < b`. The command exits with status 101. Its Cargo diagnostic points
at the function. A solver failure can also indicate an insufficient proof
procedure. The reported constraints are candidates for investigation.

The [complete example](../../examples/getting-started/src/lib.rs) includes a caller.

```rust
#[alaya::ensures(result >= a && result >= b && result >= c)]
#[alaya::ensures(result == a || result == b || result == c)]
pub fn three(a: i32, b: i32, c: i32) -> i32 {
    let ab = maximum(a, b);
    maximum(ab, c)
}
```

The driver orders callees before callers using rustc definition identities.
Each call must establish its preconditions, even if its result is ignored.
The continuation must work for *every* result allowed by the postconditions.
Try removing the second clause from `maximum`. Its implementation still
checks against the weaker contract, but `three` loses the bound on `b`.

## Call a workspace library

The [peak example](../../examples/getting-started/examples/peak.rs) is a separate
binary crate. It calls `three` and imports `maximum` under a local name.

```rust
use pure::{maximum as higher, three};

#[alaya::ensures(result >= samples.0 && result >= samples.1)]
#[alaya::ensures(result >= samples.2 && result >= floor)]
#[alaya::ensures(result == samples.0 || result == samples.1 || result == samples.2 || result == floor)]
pub fn peak(samples: (i32, i32, i32), floor: i32) -> i32 {
    let observed = three(samples.0, samples.1, samples.2);
    higher(observed, floor)
}
```

```sh
cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example peak --no-search
```

A client can rename a local path dependency in `Cargo.toml`, even when
the library belongs to a different workspace. Select the client with
`-p`. Alaya follows its calls into the current library and checks the
reachable implementations and preconditions. A call uses only the
callee's postconditions. For example, remove `&& result >= c` from
`three`. Its body still checks but `peak` loses its bound on `samples.2`.

The [linker](../../crates/cargo-alaya/src/link.rs) shares the
`maximum` implementation reached both directly and through `three`.
`examples/target/alaya/contracts/peak/example.json` carries the callees, `peak` and
its executable `main` in dependency order. It replays without looking up another contract file.
Only selected targets publish files. Select the library explicitly too
when you want all its functions checked and published.
Cross-crate calls currently require a workspace library. The client's
Lean interpretation must support any proof modules used by its callees.

## Share a predicate with a proof

An executable contract can call an integer predicate declared with
`#[alaya::logic]`. Both the [search-tree proof](../../examples/search-tree/src/lib.rs)
and the [program using it](../../examples/search-tree/client/src/lib.rs)
refer to this definition.

```rust
#[alaya::logic(id = "order.within")]
pub fn within(lo: Int, x: Int, hi: Int) -> Prop {
    lo <= x && x <= hi
}
```

The program uses its ordinary Rust path.

```rust
#[alaya::requires(search_tree::within(lo, x, hi) && 0 <= k)]
#[alaya::requires(i32::MIN <= lo * k && hi * k <= i32::MAX)]
#[alaya::ensures(result == (lo * k, x * k, hi * k))]
#[alaya::ensures(search_tree::within(result.0, result.1, result.2))]
#[alaya::using(search_tree::keys::scale_bounds(lo, x, hi, k))]
pub fn scale_key(lo: i32, x: i32, hi: i32, k: i32) -> (i32, i32, i32) {
    (lo * k, x * k, hi * k)
}
```

Run `cargo alaya --manifest-path examples/search-tree/client/Cargo.toml --no-search`.
The driver follows Rust aliases and renamed local dependencies. The
predicate can list earlier local declarations in `definitions(...)`. The
program artifact includes these bodies in dependency order, so a reader
can interpret the contract without calling any Rust descriptor factory.
The predicate names a condition. The `#[using]` clause supplies a checked
theorem about multiplication needed to establish it.

## Use a proved lemma

The [scaled example](../../examples/getting-started/examples/scaled.rs) computes
`(x + y) * scale`. When `y` is zero it skips the addition. Arithmetic
automation treats the two products as separate terms. A proof written
in Rust justifies the shortcut for both the output and the overflow check.

```rust
#[alaya::module]
pub mod algebra {
    pub fn drop_zero(
        x: Int, y: Int, scale: Int, zero: proof!(y == 0),
    ) -> proof!((x + y) * scale == x * scale) {
        calc! {
            (x + y) * scale == (x + 0) * scale by zero;
            _ == x * scale by Int::add_zero();
        }
    }
}

#[alaya::requires(-100 <= x + y && x + y <= 100)]
#[alaya::requires(-100 <= (x + y) * scale && (x + y) * scale <= 100)]
#[alaya::ensures(result == (x + y) * scale)]
#[alaya::using(algebra::drop_zero(x, y, scale))]
pub fn scaled(x: i32, y: i32, scale: i32) -> i32 {
    if y == 0 { x * scale } else { (x + y) * scale }
}
```

```sh
cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example scaled --no-search
```

The result is a [proof interface](../modules.md) and a program artifact
that contains the proof and its dependencies. Try removing `#[using]`.
The arithmetic solver alone cannot relate the two products. Try keeping
the proof and changing the branch to `if y == 1`. The lemma still checks,
but its premise no longer holds on the shortcut path.

Each `#[using]` supplies one application. Its arguments are integer
expressions over the original inputs. The proof arguments stay implicit.
Lean replays the [public theorem](../../Svr/Verification/Evidence.lean) and
specializes it at those inputs. In this example the resulting fact is
`y = 0 → (x + y) * scale = x * scale`. All premises remain conditions.
The published contract has exactly the author's preconditions.

The module path follows Rust resolution, including `use` aliases and
renamed Cargo dependencies. Enable `language` and `spec` for a local proof.
A local dependency is read from the current Cargo build. Selecting
the client alone brings in its proof dependencies and checks their evidence.
Only public monomorphic theorems with `Int` parameters are supported at
this boundary.

## Apply an associated law

An [ordering trait](models.md#associated-laws) can require transitivity
for its own comparison. Use a qualified path to fix the implementation.

```rust
#[alaya::requires(<Descending as Ordered>::le(keys.0, keys.1))]
#[alaya::requires(<Descending as Ordered>::le(keys.1, keys.2))]
#[alaya::using(<Descending as Ordered>::transitive(keys.0, keys.1, keys.2))]
#[alaya::ensures(result + keys.2 == keys.0)]
#[alaya::ensures(<Descending as Ordered>::le(keys.0, result))]
pub fn span(keys: (u32, u32, u32)) -> u32 {
    keys.0 - keys.2
}
```

Rust selects the implementation for each qualified path. The model defines
`le(a, b)` as `b <= a`. The first two clauses therefore imply that the
unsigned subtraction is safe. The last says the difference is at most the
first key. Changing the model to ascending order invalidates this contract.

A `#[ghost]` call contributes a proposition. Its arguments are integer
expressions and its result can occur under `!`, `&&`, `||`, `==` or `==>`.
The driver records the [definition](../../Alaya/Spec/Definition.lean)
and the actual arguments. Lean checks its type and [requires the kernel
to identify](../../Svr/Spec/Predicate.lean) the predicate with its
denotation in the project's library. Executable MIR cannot call a ghost.

A `#[using]` application contributes an independently proved fact.
The driver reconstructs the expected
statement from the current trait declaration and its ghost definitions.
Lean compares it with the replayed export before applying the theorem.
A previously built proof of ascending transitivity cannot be substituted
for the descending order, even when both implementations use the same
trait and theorem names. The bounds on `keys` suffice for arithmetic
automation here. The application also checks that the selected instance
actually provides the required theorem.

Run `cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example ordered --no-search`.
For separate crates in a workspace, `-p <client>` follows the selected
implementation. Use `--workspace` to publish every package. As with module
proofs, the current program interface expects `Int` arguments.

## Mutate through a reference

```rust
#[alaya::requires(*x < u8::MAX)]
#[alaya::ensures(*x == old(*x) + 1)]
pub fn inc(x: &mut u8) {
    *x += 1;
}
```

A precondition reads the entry state. In a postcondition, `*x` refers
to the final value and `old(*x)` to its entry value. Value parameters
keep their entry meaning. The caller supplies the current contents of
its loan and receives the final contents alongside the result.
[Borrowing](borrowing.md) describes NLL end points and returned references.

## What is supported?

- The driver discovers free functions and methods with bodies. The
  finite interpreter accepts safe monomorphic bodies with supported
  types and operations. A mutable value parameter such as `mut n: u8`
  still denotes its entry value in the contract. Unit results and requirements without an explicit
  postcondition are valid. `result` is reserved in contract clauses.
- The scalar layout supports machine integers, booleans, tuples,
  fieldless enums with consecutive discriminants from zero and
  [signed integer newtypes](models.md#expose-a-private-integer-field)
  without destructors. Clauses can project fields, compare integers, use
  structural equality, `!`, `&&`, `||` and `==>`, and refer to constants or
  enum variants. Arithmetic in clauses is mathematical. Typed literals
  must still fit their Rust types.
- [Capturing closures](../../examples/getting-started/examples/captures.rs)
  contribute a separate Rust body. A direct `Fn` call shares the environment,
  `FnMut` borrows it exclusively and `FnOnce` can consume it. The current
  fragment supports nonempty environments containing ordinary values moved
  or copied into the closure. Subsequent calls see the updated fields.
  In `until_stop` a zero input makes the closure loop forever. The verified
  postcondition gives both the return value and the updated capture on
  any call that returns. Both the closure and its caller have WP.
  [Passing a closure to a generic function](../../examples/getting-started/examples/map.rs)
  uses `#[operation(fn(s: &mut (u32,), x: u16) -> u32)]` on a
  parameter `f: &mut F` where `F: FnMut(T) -> U`. The first
  argument of the operation describes the captures in declaration order.
  In the callback's clauses `s.0` denotes the captured field. The
  function's clauses name it as `f.0`. The executable Rust parameter
  keeps its generic type. The proof covers providers with the declared
  layout and behavior at `T = u16, U = u32`. The verification report
  lists these bindings. Bare type parameters in the arguments and result
  of `FnMut` are instantiated throughout the function, including temporary
  tuples and slice elements. Linking checks the type arguments as well as
  the callback contract. Use `.model()` for mathematical comparisons across
  widths. Only lossless widening integer casts are accepted in the body.
  A `#[total]` on this
  parameter makes termination part of the callback's contract.
- Local assignments, `if`, simple `match`, direct calls, [function pointer parameters](../proof-mode.md#call-an-operation-twice), [shared loans](borrowing.md#shared-references),
  exclusive loans, reborrows and certain returned scalar projections are supported. A
  failed assertion must be unreachable unless the function explicitly
  permits [unwinding](predicates.md#specify-both-exits).
  The [planner](../../Svr/VC/Plan.lean) handles loops when it can find
  a stable header and an invariant. A total proof also needs a decrease
  on each reachable back edge.
  For integer and boolean boxes, SVR automatically passes the allocation
  ticket and the typed contents with each owned pointer. For example,
  `fn new(x: u32) -> Box<u32> { Box::new(x) }` and
  `fn read(b: Box<u32>) -> u32 { *b }` both verify without annotations.
  The default contract hides the returned contents. To prove that
  `read(new(x)) == x` from the two contracts, state the value in their
  [resource predicates](predicates.md#allocate-and-release-a-box).
  A generic body can move thin `Box<T>` and `Option<Box<T>>` handles.
  An operation on a [boxed field](predicates.md#reverse-an-owned-chain) needs
  a known layout for that field. General pointer arithmetic remains unsupported.
- For indexed memory, [predicate contracts](predicates.md) add a
  user-defined spatial assertion to the ABI conditions. They can use a
  recursively defined invariant and a mathematical natural-valued rank.
  Calls require a corresponding predicate interface on the provider.
- Arithmetic includes `+`, `-`, negation and multiplication. Every
  intermediate write must fit its machine range in debug and release
  builds. `x + 1` for an arbitrary `u8` needs a guard or a precondition.
  Lean simplification and `omega` handle the built-in arithmetic goals.
  Nonlinear arithmetic may require a proved lemma. `--no-search` controls
  proof-module search. It leaves these arithmetic checks enabled.

`check` reports unsupported bodies. An unsupported function with a
contract or an inline script fails the check. Use `--deny-unverified` or
`build` to reject **any** unsupported body, uninterpreted declaration or
empty selection. A supported body with an unproved VC always fails.

## Correctness modes

Every supported Rust body has a safety obligation, including functions
without contracts. The default guarantee is partial correctness (`WP`).
The program must be able to take every required step. If it returns,
its result and resources must satisfy the postcondition. A safe loop may
run forever. An overflow inside it still fails verification.

A function returning `!` can be called through its checked contract.
The caller proves the input obligations and inherits the callee's
correctness guarantee. No normal result is admissible on that branch.
For example [the service client](../../examples/proof-mode/examples/serve.rs)
proves that any actual return has mode zero and returns the ready value.
A panic still needs an explicit unwind rule or a proof of unreachability.

Compare [two counters](../../examples/getting-started/examples/correctness.rs) with the same result condition.
Use `#[alaya::total]` on a function to require termination (`TWP`).
An enclosing Alaya attribute can also read `#[total]`. A function
pointer parameter can require a total operation with `#[total]`, as in
[the operation client](../../examples/proof-mode/examples/operations.rs).
The caller must supply a provider with the required guarantee.

SVR first tries to prove TWP using the program graph, loop measures and
callee guarantees. Every reachable call in a TWP proof must itself
guarantee termination. Both ordinary and spatial preconditions can
exclude a call. For instance, owning the first cell of a nonempty slice
can rule out a WP-only callback guarded by `xs.is_empty()`.
A default request may fall back to a fresh WP proof.
An explicit total request fails if the stronger proof fails. Look for
`[WP]`, `[TWP]` or `[TWP inferred]` in Cargo output. The JSON event
`svr-function` separates `requested` from `established`. A previously
inferred guarantee is checked again when its inputs change.

For a body without clauses, [result inference](../../Svr/VC/Infer.lean)
can follow returning branches past a branch with no path to a return.
The proof still checks every reachable step inside that branch. When a
loop can lead to a return, write a contract to relate the result to the
inputs across iterations.

The set of allowed exits is independent of termination. By default,
only normal returns satisfy the contract. A function can opt into verified
cleanup with `#[alaya::may_unwind]` when it returns `()`, integers, booleans
or tuples, arrays and records of those types without destructors. Its
postcondition applies on both exits, including for a total proof. The
report states `normal and unwind exits` and includes `may_unwind` in JSON.

Use `unwound()` only in postconditions. Its value is `0` on a normal
return and `1` on unwinding. Reading `result` or any of its fields
requires a normal return.
The checker respects short-circuiting in `&&` and `||`. For example,
`#[alaya::ensures(unwound() == 1 || result == 19)]` constrains only the
normal result. Reversing the two operands would require a normal exit
on every terminating path, because the left side would read `result`
unconditionally. Both paths can observe final reference fields and
compare them with `old(...)`. In [`install`](../../examples/getting-started/examples/correctness.rs)
a failed bounds check preserves both fields of the old window. See [both exits](predicates.md#specify-both-exits)
for the corresponding spatial contract.

## Loops

Attach `#[alaya::invariant(...)]` to a boolean `while` or a `loop`.
It accepts the [same assertions](../proof-mode.md#use-one-assertion-at-a-contract-a-loop-and-a-statement)
as `requires`, `ensures` and `proof!`. Multiple invariants combine by
separating conjunction. Use `#[alaya::decreases(expr)]` to choose a
measure. The verifier interprets the integer expression as a natural
number, mapping negative values to zero. The attributes support `while let`.
The marker precedes the match and its pattern bindings. `for` is unsupported.

An enclosing `#[alaya::requires(...)]`, `#[alaya::ensures(...)]`,
`#[alaya::total]`, `#[alaya::decreases(...)]` or `#[alaya::using(...)]` macro reads these attributes when it expands
the function. It places a proof marker before the `while` test or at
the top of the `loop` body. Without an enclosing macro, the loop
attributes expand directly. On the pinned Rust nightly, enable
`#![feature(stmt_expr_attributes, proc_macro_hygiene)]` in that case.
The [downstream tests](../../tests/differential/programs/annotated_loops.rs)
exercise both forms, labeled loops and nested loops.

The [loop rules](../../Svr/VC/Loop.lean) check the invariant on
entry even if the body never runs. Every back edge must reestablish
the assertion. TWP additionally requires strict decrease. An explicit
`#[decreases(...)]` must be proved even under WP. The verifier checks
the exit against the requested postcondition. When annotations are
omitted the [planner](../../Svr/VC/Plan.lean) can propose bounds,
unconditional header assertions and a counter. See the
[unannotated loops](../../tests/differential/programs/loops.rs).
The runtime interpreter's fuel is separate from the termination proof.

## Recursive functions

The [recursion examples](../../examples/getting-started/examples/recursion.rs)
include a self-call under a mutable loan, two mutually recursive
contracts and a counter that resets. Give each function a contract that suffices for its callers.
The proof checks every body against those contracts before making the
group available to other code.

For direct calls with field contracts the [planner](../../Svr/VC/Rank.lean)
looks for a counter, a distance to a bound, or two counters ordered
lexicographically. In `advance` the rank is `limit - start`. In `units`
it can be `256 * pairs + pending` because `pending` is a byte. These
expressions use mathematical integers. Negative results count as zero.

For a custom rank, put `#[alaya::decreases(expr)]` on the recursive
function. The integer expression refers to parameters at entry. In
`fusions` either color count can increase, but `red + blue` drops by one
whenever two tokens fuse. The declaration is binding under both WP and
TWP. A valid stack bound leaves the termination of any loops to be proved
separately. A nonrecursive function rejects this attribute.

Mutual recursion can use a phase to distinguish calls that pass the
counter unchanged. For example, if `left(n)` calls `right(n - 1)` and
`right(n)` calls `left(n)`, ranks `2 * n` and `2 * n + 1` work.
Members can have different argument orders and different rank expressions.
The planner supplies candidates for members without a declaration.
Lean checks strict decrease on every reachable internal call. The rank
must fit the proposed stack reservation, which currently supports up to
`2^32` activations. A wider integer can use a precondition to bound the
distance. These are bounds in the SVR memory
model. They do not estimate a native thread's stack size.

A function can finish its recursive descent and loop forever. That
behavior can still satisfy WP. Each member of a recursive group publishes
its own guarantee. If an inferred TWP fails, the verifier checks the entire
group again with WP for that member. A TWP caller can still rule out the
call using its precondition. An unbounded chain of stack allocations
cannot pass this check. Linking rechecks the induction, including the
actual import identities, even when it reuses a separately compiled
caller. See the [replay test](../../tests/differential/programs/Recursion.lean).

## Replay from Lean

Run `cargo alaya build --manifest-path examples/getting-started/Cargo.toml --lib` in the checkout. The following Lean
file at the root rechecks the artifact and installs theorems under the
current namespace.

```lean
import Svr.Verification.Check
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
#alaya_program "examples/target/alaya/contracts/pure/lib.json"

#check checked.«pure::three».cfg
#check checked.«pure::three».binding
#check checked.«pure::three».valid
#check checked.«pure::three».implements
#check checked.«pure::three».spatial
#check checked.«pure::three».framed
#check checked.«pure::three».total

#guard (match checked.«pure::three».run 1024 (Svr.Semantics.ofFields [-8,12,3]) with
    | .returned out => some (out 0)
    | _ => none) == some 12
```

Use `lake env lean File.lean` to check the file. The path is relative to
the Lean file. For Lake builds declare the JSON as an input dependency.
Cargo publishes the graph, including private functions needed for replay,
to `<target-dir>/alaya/contracts/<crate>/<kind>.json`. Use distinct target
directories to retain several configurations.

The runner reports `.returned`, `.timeout` or `.fault`. For a legal input
the `.implements` theorem supplies a bound above which every run returns
the same result. Build the `ordered` target above to check this arithmetic
consequence in another file.

```lean
import Svr.Verification.Check
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384
#alaya_program "examples/target/alaya/contracts/ordered/example.json"

open Svr.Semantics Svr.Rust Svr.Spec

theorem span_result (a b c : Int) (ha : a ≤ 4294967295) (hab : b ≤ a)
    (hbc : c ≤ b) (hc : 0 ≤ c) :
    ∃ r, (∃ n, ∀ fuel ≥ n,
      checked.«ordered::span».run fuel (ofFields [a,b,c]) = .returned r)
      ∧ r 0 + c = a := by
  obtain ⟨r, actual, post⟩ := checked.«ordered::span».implements
    (ofFields [a,b,c]) (by
      refine ⟨?_, rfl, hab, hbc, trivial⟩
      change 0 ≤ a ∧ a ≤ 4294967295 ∧ 0 ≤ b ∧ b ≤ 4294967295 ∧
        0 ≤ c ∧ c ≤ 4294967295 ∧ True
      exact ⟨by omega, ha, by omega, by omega, hc, by omega, trivial⟩)
  have eq : bit (r 0 + c = a) = 1 := post.2.2.2.1
  exact ⟨r, actual, by simpa [bit] using eq⟩
```

## Reuse a client proof

`cargo alaya build` follows calls and publishes an implementation-independent
[client manifest](../../crates/svr-ir/src/wire.rs) under
`<target-dir>/alaya/clients/<crate>/<kind>.json`. The standard checker can
also save proof terms for automatic client VCs in `<kind>.proofs.json`.
A subsequent `check` or `build` can skip proof search when the client CFG,
scripts, proof imports, contract and public slots match. The kernel checks
the candidate against today's obligation. Invalid candidates fall back to
ordinary proof search. Only `build` publishes artifacts.

The full artifact retains the actual provider IDs. [Slot resolution](../../Svr/Link/Resolve.lean)
and [linking](../../Svr/Verification/Link.lean) run on every check. Explicit
proof scripts with named rules, local references or holes are always processed
again. With `--message-format=json` a `svr-client-replay` event identifies a
successful reuse. [Separate Lean compilation](borrowing.md#check-the-concrete-provider-proofs)
also supports linking the exact same compiled client theorem to two providers.

## What does the theorem establish?

1. The [attributes](../../crates/alaya-macros/src/spec/function.rs) let rustc
   typecheck clauses. The driver reads their [HIR](../../crates/svr-rustc/src/spec/contract.rs)
   and the [MIR](../../crates/svr-rustc/src/mir.rs) of executable code
   in one session. The IR retains physical field offsets and projections.
   Contracts use mathematical observations in declaration order.
2. [Verification](../../Svr/Verification/Check.lean) checks the contract,
   script table, loan transitions and every edge of the [plan](../../Svr/VC/Plan.lean).
   The [soundness theorem](../../Svr/VC/Soundness.lean) establishes `.cfg`
   for every environment satisfying the public slots.
3. `.binding` connects each slot to the actual provider.
   With TWP, `.valid` gives existence of a permitted result and `.implements`
   connects that contract to the [interpreter](../../Svr/Semantics/Run.lean).
4. `.spatial` gives the [typed spatial contract](../../Svr/Logic/Program/Contract.lean).
   Its postcondition can supply another call on the same heap. `.framed`
   carries the execution evidence used by [Noel adequacy](../../Svr/Logic/Program/Adequacy.lean).
   Both modes export `.safe` for compatible initial heaps. TWP adds `.total`.
5. [`.runSafe` and `.runBytesSafe`](../../Svr/Logic/Program/Progress.lean)
   rule out a fault at every fuel bound for inputs satisfying the contract,
   including valid decoding for byte calls. A returned result carries the
   audited execution and postcondition. A timeout makes no termination claim.

The theorem begins at the decoded graph. Extraction of Rust clauses,
operations and layouts depends on the driver and rustc. Replaying a saved
file checks that artifact. Use `cargo alaya` on the source to bind the result
to a current build.
