# Rust input to the verification boundary

Run [`cargo alaya`](../../docs/compiler.md) from the repository root or
the SVR directory. Rustup selects the [pinned driver](../../rust-toolchain.toml).
The compiler and Lean are separate processes. A successful compilation
alone does not establish any contract.

```sh
cargo alaya inspect -p svr-spec --lib
cargo alaya inspect -p svr-spec --lib --features svr-borrow/raw
cargo alaya extract
cargo alaya verify compiler
```

## What the compiler contributes

* [Specification macros](../crates/spec-macros/src) handle the resource
  predicates and bind Rust observations to mathematical parameters. They
  pass the parsed member and clause trees to [Alaya math](../../rust/alaya/src/math.rs).
  The macro host emits typed definitions. The selected dictionary checks
  those definitions together again. It contains no runtime target.
* [Type selection](../compiler/selection.rs) resolves the original `T`
  of each `Declaration<T>` in the [registry](../crates/spec/src/lib.rs).
  Rustc normalizes `<T as Model>::Value`, including for generic pairs,
  boxes and loans. The [comparison](../compiler/check.rs) checks both the
  machine width and the mathematical sort.
* For each contracted method the driver uses `Instance::try_resolve`
  and checks the selected `DefId`. It follows only copies, moves and
  reborrows around a direct call in MIR. Arguments must occur in the
  original order, and the result must reach the return place. Indirect
  calls, additional effects and ambiguous exports are rejected.
* The public name is resolved from the callee's actual `DefId`. In
  [the selector](../crates/spec/src/selectors.rs), `select_larger` is
  an import alias. Its target is `svr_borrow::larger_mut`. Safe and raw
  builds must agree on the [public dispatch](../fixtures/dispatch.json)
  and differ in the selected provider. Session-local identifiers stay
  inside rustc.
* [The visitor projector](../compiler/trees.rs) reads typed HIR and
  resolves patterns, local bindings, recursive calls, `Box::new` and
  `Clone::clone`. [The borrowing check](../compiler/borrow.rs) compares
  client operands and control flow across both providers. Neither
  depends on rustc's text dump of MIR.

## Independent checks

[Lean](../Svr/Model/Selection.lean) matches the
[logical declarations](../fixtures/selectors.json) against the dispatch
table by trait, implementation and method. It checks the signature,
public symbol and the meanings of all member definitions. Missing,
ambiguous or mismatched entries cannot select a contract. The
[provider proofs](models.md) establish the resulting claims for the
modeled executions. The two by-value visitors additionally have exact
[source checks](runtime.md).

The [compiler controls](../scripts/compiler.py) mutate isolated copies.
Swapping `i32` with `i64` leaves the erased model unchanged. Rebinding an
import leaves its clauses unchanged. Both must fail. Other cases reverse
call arguments, discard a return value or change a visitor branch.
The ordinary acceptance suite also exercises provider replacement,
resource authority and isolated client replay.
