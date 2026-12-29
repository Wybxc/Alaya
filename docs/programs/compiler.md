# Rust input to the verification boundary

Run [`cargo alaya`](../compiler.md) from the repository root. Rustup selects the [pinned driver](../../rust-toolchain.toml).
The compiler and Lean are separate processes. A successful compilation
alone does not establish any contract.

```sh
cargo run --manifest-path tests/Cargo.toml --locked -p compiler-probe -- contracts
cargo alaya inspect --manifest-path examples/contracts/Cargo.toml --lib
cargo alaya inspect --manifest-path examples/contracts/Cargo.toml --lib --features raw
cargo xtask extract
cargo xtask test compiler
```

## Default program verification

`cargo alaya check` collects [MIR and borrow facts](../../crates/svr-rustc/src)
for ordinary executable functions. [The program verifier](pure.md) checks
the supported bodies without a registration table. On each concrete
implementation of a `#[alaya::model]` trait it checks the declared
promises with the resolved ghost definitions.

For an associated law, [rustc](../../crates/svr-rustc/src/declarations/laws.rs)
selects the concrete implementation and reads the required signatures from
the trait. The [elaborator](../../crates/alaya-elab/src/language/associated.rs)
specializes them with the selected definitions. The [program builder](../../crates/svr-ir/src/linking.rs)
accepts only resolved mathematical laws. Lean checks the imported theorem
against the expected statement.

The following sections cover the additional comparisons that
`cargo xtask extract` runs with the [test probe](../../tests/differential/compiler/driver).

## What the compiler contributes

* [Specification macros](../../crates/alaya-macros/src/spec) handle the resource
  predicates and bind Rust observations to mathematical parameters. They
  pass the parsed member and clause trees to [Alaya math](../../crates/alaya-elab/src/math.rs).
  The macro uses one typed definition for the Rust constructor and
  compiler descriptor. The [dictionary reader](../../crates/svr-rustc/src/declarations/dictionary.rs)
  gets promises from the trait and ghost definitions from the selected
  implementation. It checks the definitions in declaration order. A
  dictionary cannot choose the executable target.
* [Type selection](../../tests/differential/compiler/driver/src/selection.rs) resolves the original `T`
  of each `Declaration<T>` in the [test registry](../../tests/differential/compiler/registry/src/lib.rs).
  Rustc normalizes `<T as Model>::Value`, including for generic pairs,
  boxes and loans. The [comparison](../../tests/differential/compiler/driver/src/check.rs) checks both the
  machine width and the mathematical sort.
* The [registry reader](../../tests/differential/compiler/driver/src/registry.rs)
  uses rustc constant evaluation for `MODELS`. `Sort::SHAPE`, `Model::VIEW`
  and `Ownable::OWN` are constants. The active Cargo target supplies every
  projection and resource. Checking a library compiles no sibling exporter.
  `cargo xtask extract` additionally compares the Rust serializer with
  the reviewed inputs under both configurations.
* For each selector method the test probe uses `Instance::try_resolve`
  and checks the selected `DefId`. It follows only copies, moves and
  reborrows around a direct call in MIR. Arguments must occur in the
  original order, and the result must reach the return place. Indirect
  calls, additional effects and ambiguous exports are rejected.
* The public name is resolved from the callee's actual `DefId`. In
  [the selector](../../examples/contracts/src/selectors.rs), `select_larger` is
  an import alias. Its target is `borrowing::larger_mut`. Safe and raw
  builds must agree on the [public dispatch](../../tests/differential/compiler/fixtures/dispatch.json)
  and differ in the selected provider. Session-local identifiers stay
  inside rustc.
* [The visitor projector](../../tests/differential/compiler/driver/src/trees.rs) reads typed HIR and
  resolves patterns, local bindings, recursive calls, `Box::new` and
  `Clone::clone`. [The borrowing check](../../tests/differential/compiler/driver/src/borrow.rs) compares
  client operands and control flow across both providers. Neither
  depends on rustc's text dump of MIR. The two MIR readers use optimization
  level zero for MIR. The [Cargo release profile](../../examples/Cargo.toml) keeps
  overflow checks enabled for the borrowing client, matching the
  explicit overflow edges in its checked semantics.

## Independent checks

[Lean](../../tests/differential/compiler/lean/CompilerTest/Selection.lean) matches the
[logical declarations](../../tests/differential/compiler/fixtures/selectors.json) against the dispatch
table by trait, implementation and method. It checks the signature,
public symbol and the meanings of all member definitions. Missing,
ambiguous or mismatched entries cannot select a contract. The
[provider proofs](models.md) establish the resulting claims for the
modeled executions. The two by-value visitors additionally have exact
[source checks](runtime.md).

The [compiler controls](../../tests/differential/compiler/verify.py) mutate isolated copies.
Swapping `i32` with `i64` leaves the erased model unchanged. Rebinding an
import leaves its clauses unchanged. Both must fail. Changing a ghost
predicate while preserving its runtime call must also fail. Other cases
reverse call arguments, discard a return value or change a visitor branch.
The ordinary acceptance suite also exercises provider replacement,
resource authority and isolated client replay.
