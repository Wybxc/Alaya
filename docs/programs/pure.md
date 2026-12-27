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

## What is supported?

- Annotate safe, monomorphic free functions with an explicit return type
  and immutable parameter names. Supply at least one `#[ensures(...)]`.
  Repeated clauses are conjoined. `result` is reserved for postconditions.
- Use integers of any machine width, booleans, tuples and fieldless
  enums with consecutive discriminants starting at zero and no destructor.
  Clauses can project tuple fields, compare integers, use structural equality
  and refer to constants or enum variants. Use `!`, `&&`, `||` and
  `==>` as in [proof types](../language.md#connectives). Arithmetic in
  clauses is mathematical.
  The parameters in a postcondition always refer to the inputs at entry.
- Write local bindings, assignments, `if`, simple `match` expressions and
  direct calls to other annotated functions in the same target. The driver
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
   Lean constructs the statement for each function from its contract and body.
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
