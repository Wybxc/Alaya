# Module map and migration

Use the [root workspace](repositories.md) for both Rust and Lean. Downstream
Lake dependencies use the package name `svr`. The command remains `cargo alaya`.
Rebuild generated program artifacts with `cargo alaya build`. Replay expects
`svr/program/1`, including indexed control flow, loans and a separate proof table.

| Task | Current entry point |
| --- | --- |
| Check ordinary functions | Run `cargo alaya`. Remove the old function opt-in attribute and use [optional clauses](pure.md) directly. |
| Prove a local VC | Use [`proof!` in executable Rust](pure.md#prove-a-condition-at-a-statement). |
| Define ghost members and associated laws | Put `#[alaya::model]` on the [trait and implementation](models.md). |
| Write proof expressions | Use [Alaya's proof modules](../language.md), supported by [`Alaya.Proof`](../../Alaya/Proof) and [`Alaya.Language`](../../Alaya/Language). |
| Use cut, existential elimination or a proof plan | Import [`Alaya.Logic`](../../Alaya/Logic.lean) or [`Alaya.Proof.Context`](../../Alaya/Proof/Context.lean). |
| Define a contract or compute a WP | Import [`Svr.Spec.Contract`](../../Svr/Spec/Contract.lean) and [`Svr.Program`](../../Svr/Program.lean). |
| Reason about permissions | Import [`LifetimeLogic`](../../LifetimeLogic.lean). Use [`Svr.Validation.Borrow`](../../Svr/Validation/Borrow) for the concrete Rust model. |
| Add a MIR operation | Extend the [extractor](../../crates/cargo-alaya/src/rust), [Rust graph](../../Svr/Rust) and [translation](../../Svr/Program/Lower.lean). |
| Replay program evidence | Use [`Svr.Verification`](../../Svr/Verification), [`Svr.Verify`](../../Svr/Verify.lean) or the [checker executables](../../Checker). |
| Add resource effects or a runtime interpretation | Use [`Svr.Validation.Resource`](../../Svr/Validation/Resource), [`Svr.Validation.Runtime`](../../Svr/Validation/Runtime) and [`Svr.Validation.Transform`](../../Svr/Validation/Transform). |
| Link providers to clients | See [`Svr.Link`](../../Svr/Link), the [workspace linker](../../crates/cargo-alaya/src/link.rs) and [limits](../../examples/limits). |

## Author model

A declaration accepts mathematical inputs followed by evidence. The result
is a proof value. Ordinary Rust-looking bindings and expressions introduce,
transform and return evidence. An existential package can be forwarded
without inventing a witness, or unpacked in a continuation valid for every
result. The [explicit client](../../examples/limit-client/src/direct.rs) passes
proofs directly. Its [search-assisted counterpart](../../examples/limit-client/src/proofs.rs)
uses `auto()` at specific argument positions under the same convention.

The shared [header](../../Alaya/Language/Linking/Interface.lean)
has one list of laws. The producer cannot mark its own proof as an
executable contract. [The verifier](../../Svr/Validation/Limits/Public.lean) chooses the
runtime laws after checking the profile and the exact public declarations.
[Trace checking](../../Svr/Link/Trace.lean) receives this separate list and
compares it with actual calls and the returned operand.

There are no legacy parser modes, compatibility crates or re-export shims.
Inside `#[alaya::module]`, use `proof!` and `exists!` as proof types.
Use `#[logic]` to define predicates, as in [the public API](../../examples/limits/src/verification.rs).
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
lake build svr-proof
cargo build --locked -p alaya -p laws
cargo alaya extract
lake env python3 validation/scripts/books.py
```

The staged inputs and pure wire formats use Alaya's names. Execution
receipts retain SVR identifiers because their meaning depends on SVR's
source interpreters. Noel is used in the borrow experiments. Neither Rust
execution semantics nor Noel is needed by Alaya's proof language.
