# Verify a Rust function

In a [new Cargo project](../compiler.md#a-separate-cargo-target) using
`alaya` with the `spec` feature, put the contract on the function itself.
The default features include `spec`.

```rust
use alaya::spec;

#[spec]
#[ensures(result >= a)]
#[ensures(result >= b)]
#[ensures(result == a || result == b)]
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

The [complete example](../../examples/pure/src/lib.rs) includes a caller.

```rust
#[spec]
#[ensures(result >= a && result >= b && result >= c)]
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

The [peak example](../../examples/pure/examples/peak.rs) is a separate
binary crate. It calls `three` and imports `maximum` under a local name.

```rust
use alaya::spec;
use pure::{maximum as higher, three};

#[spec]
#[ensures(result >= samples.0 && result >= samples.1)]
#[ensures(result >= samples.2 && result >= floor)]
pub fn peak(samples: (i32, i32, i32), floor: i32) -> i32 {
    let observed = three(samples.0, samples.1, samples.2);
    higher(observed, floor)
}
```

```sh
cargo alaya build -p pure --example peak --no-search
```

The same command works for a client package with a path dependency in
its workspace, including a renamed dependency. Select the client with
`-p`. Alaya follows its calls into the current library and checks the
reachable implementations and preconditions. A call uses only the
callee's postconditions. For example, remove `&& result >= c` from
`three`. Its body still checks but `peak` loses its bound on `samples.2`.

The [linker](../../crates/cargo-alaya/src/pure/link.rs) shares the
`maximum` implementation reached both directly and through `three`.
`target/alaya/contracts/peak/example.json` carries all three functions in
dependency order. It replays without looking up another contract file.
Only selected targets publish files. Select the library explicitly too
when you want all its annotated functions checked and published.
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
#[alaya::spec]
#[requires(search_tree::within(lo, x, hi) && 0 <= k)]
#[requires(i32::MIN <= lo * k && hi * k <= i32::MAX)]
#[ensures(result == (lo * k, x * k, hi * k))]
#[ensures(search_tree::within(result.0, result.1, result.2))]
#[using(search_tree::keys::scale_bounds(lo, x, hi, k))]
pub fn scale_key(lo: i32, x: i32, hi: i32, k: i32) -> (i32, i32, i32) {
    (lo * k, x * k, hi * k)
}
```

Run `cargo alaya --manifest-path examples/search-tree/client/Cargo.toml --no-search`.
The driver follows Rust aliases and renamed workspace dependencies. The
predicate can list earlier local declarations in `definitions(...)`. The
program artifact includes these bodies in dependency order, so a reader
can interpret the contract without calling any Rust descriptor factory.
The predicate names a condition. The `#[using]` clause supplies a checked
theorem about multiplication needed to establish it.

## Use a proved lemma

The [scaled example](../../examples/pure/examples/scaled.rs) computes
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

#[alaya::spec]
#[requires(-100 <= x + y && x + y <= 100)]
#[requires(-100 <= (x + y) * scale && (x + y) * scale <= 100)]
#[ensures(result == (x + y) * scale)]
#[using(algebra::drop_zero(x, y, scale))]
pub fn scaled(x: i32, y: i32, scale: i32) -> i32 {
    if y == 0 { x * scale } else { (x + y) * scale }
}
```

```sh
cargo alaya build -p pure --example scaled --no-search
```

The result is a [proof interface](../modules.md) and a program artifact
that contains the proof and its dependencies. Try removing `#[using]`.
The arithmetic solver alone cannot relate the two products. Try keeping
the proof and changing the branch to `if y == 1`. The lemma still checks,
but its premise no longer holds on the shortcut path.

Each `#[using]` supplies one application. Its arguments are integer
expressions over the original inputs. The proof arguments stay implicit.
Lean replays the [public theorem](../../Alaya/Program/Evidence.lean) and
specializes it at those inputs. In this example the resulting fact is
`y = 0 → (x + y) * scale = x * scale`. All premises remain conditions.
The published contract has exactly the author's preconditions.

The module path follows Rust resolution, including `use` aliases and
renamed Cargo dependencies. Enable `language` and `spec` for a local proof.
A workspace dependency is read from the current Cargo build. Selecting
the client alone brings in its proof dependencies and checks their evidence.
Only public monomorphic theorems with `Int` parameters are supported at
this boundary.

## Apply an associated law

An [ordering trait](models.md#associated-laws) can require transitivity
for its own comparison. Use a qualified path to fix the implementation.

```rust
#[spec]
#[requires(<Descending as Ordered>::le(keys.0, keys.1))]
#[requires(<Descending as Ordered>::le(keys.1, keys.2))]
#[using(<Descending as Ordered>::transitive(keys.0, keys.1, keys.2))]
#[ensures(result + keys.2 == keys.0)]
#[ensures(<Descending as Ordered>::le(keys.0, result))]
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
to identify](../../Alaya/Program/Predicate.lean) the predicate with its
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

Run `cargo alaya build -p pure --example ordered --no-search`.
For separate crates in a workspace, `-p <client>` follows the selected
implementation. Use `--workspace` to publish every package. As with module
proofs, the current program interface expects `Int` arguments.

## What is supported?

- Annotate safe, monomorphic free functions with an explicit return type
  and immutable parameter names. Supply at least one `#[ensures(...)]`.
  Repeated clauses are conjoined. `result` is reserved for postconditions.
- Use integers of any machine width, booleans, tuples and fieldless
  enums with consecutive discriminants starting at zero and no destructor.
  Clauses can project tuple fields, compare integers, use structural equality
  and refer to constants or enum variants. Use `!`, `&&`, `||` and
  `==>` as in [proof types](../language.md#connectives). Arithmetic in
  clauses is mathematical. An integer literal must still fit its Rust
  type, including when overflow warnings are disabled.
  The parameters in a postcondition always refer to the inputs at entry.
- Wrap a signed integer in a non-generic tuple struct or named struct
  with one field and no destructor. Use [`impl Model`](models.md#expose-a-private-integer-field)
  to expose `x.model()` to a client without making the field public.
  A private representation still has the underlying machine bounds.
- Write local bindings, assignments, `if`, simple `match` expressions and
  direct calls to other annotated functions in the workspace. The driver
  accepts a finite set of MIR operations. It rejects loops, recursive calls,
  references and unsupported operations. A path depth and total expansion
  budget bound tree construction. In particular, overloaded operators and
  external functions do not gain contracts from their names.
- Arithmetic includes `+`, `-`, negation and multiplication. Bounds are
  checked at each write, including intermediate results and release builds.
  For example, `n + 1` for `n: u8` needs `#[requires(n < u8::MAX)]`.
  The checker reduces the resulting propositions with Lean simplification
  and `omega`. General nonlinear arithmetic may require a stronger proof.
  `--no-search` disables proof-language search. These built-in arithmetic
  checks always run.

An unannotated Rust function can coexist with these functions. Only checked
functions get a verification result. Use `cargo alaya --deny-unverified`
to reject an empty selection or model and trait declarations requiring
a separate interpretation. Use the [SVR guides](models.md) for types and
resources that require a different execution model.

## Replay from Lean

From the Alaya checkout run `cargo alaya build -p pure --lib`. In a Lean
file in the checkout root, the following command rechecks the artifact
and installs theorems under the current namespace.

```lean
import Alaya.Program.Check
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
#alaya_program "target/alaya/contracts/pure/lib.json"

#check checked.«pure::three»
#check checked.«pure::three».valid
#check checked.«pure::three».implements

example : ((checked.«pure::three».run (fun | 0 => -8 | 1 => 12 | _ => 3)).map
    (fun out => out 0)) = some 12 := by rfl
```

Use `lake env lean File.lean` to check the file. The path is relative to
the Lean file. For Lake builds, declare the JSON as an input file and
a dependency of its consumer to track changes. The export path is
`<target-dir>/alaya/contracts/<crate>/<kind>.json`. A build records the
selected target configuration. Use distinct target directories to keep
several configurations. Private functions needed for replay are visible
in the artifact.

To use an interpreted condition in a further proof, build the `ordered`
example above. This client derives the arithmetic result on every admissible
triple, using only the public `.implements` theorem.

```lean
import Alaya.Program.Check
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
#alaya_program "target/alaya/contracts/ordered/example.json"

open Alaya.Program.Pure

example (a b c : Int) (ha : a ≤ 4294967295) (hab : b ≤ a) (hbc : c ≤ b) (hc : 0 ≤ c) :
    ∃ r, checked.«ordered::span».run (fun | 0 => a | 1 => b | _ => c) = some r ∧ r 0 + c = a := by
  obtain ⟨r, actual, post⟩ := checked.«ordered::span».implements
    (fun | 0 => a | 1 => b | _ => c) (by
      simp [Signature.contract, fits, Expr.eval, Op.apply, bit]
      <;> repeat' first | apply And.intro | assumption | omega)
  refine ⟨r, actual, ?_⟩
  simp [Signature.contract, fits, Expr.eval, Op.apply, bit] at post
  omega
```

## What does the theorem establish?

1. The [attribute](../../crates/alaya-macros/src/spec/function.rs) emits a
   nested predicate function for rustc to typecheck. The driver reads those
   [HIR expressions](../../crates/cargo-alaya/src/pure/contract.rs) and the
   [executable MIR](../../crates/cargo-alaya/src/pure/mir.rs) in the same
   compiler session. Products occupy consecutive scalar slots. The target
   determines the integer ranges. `cargo alaya inspect` shows both the IR
   and the diagnostic source map.
2. [The decoder](../../Alaya/Program/Check.lean) checks scopes, instruction
   shapes, destinations and the dependency order. The JSON supplies data.
   Lean interprets each predicate in the selected basis and constructs
   the statement for each function from its contract and body.
3. [The symbolic semantics](../../Alaya/Program/Pure.lean) gives each body
   an Alaya block. `Function.Correct` is a weakest-precondition check with no
   fallthrough. `.valid` gives existence of a permitted result for every legal
   input. Only a checked signature and its validity cross a call boundary.
4. [The interpreter](../../Alaya/Program/Run.lean) executes the bodies and
   uses the actual result of each call. `.implements` proves that `.run`
   returns successfully and satisfies the postcondition on every input
   meeting the precondition. The kernel checks the proofs and the verifier
   audits their transitive axiom dependencies.

The checked statement covers the decoded IR. The relationship to Rust relies
on the driver, rustc and the lowering of clauses, operations and layouts.
Replaying a saved file alone cannot certify that it matches a particular
source checkout or binary. Run `cargo alaya` against that source to bind
the result to the current build.
