# One proof language and a separate execution model

[Alaya and SVR](repositories.md) share a single Cargo workspace. The
SVR Lake project imports Alaya from its parent. The
[compiler command](../compiler.md) selects Rust modules and
resolves concrete types and calls before independent replay.

| Layer | Owner and implementation |
| --- | --- |
| Mathematical definitions and goal descriptors | Alaya's [`logic` and `goal` attributes](../../crates/alaya-macros) |
| Rust module capture, name resolution, inference, scoped proof programs | [`alaya::language`](../../crates/alaya-core/src/language) |
| Generic tactics, solver requests, cache keys, certificates and quotation | [Alaya Rust API](../rust.md) |
| Permissions, obligation generation, independent review and exact source recovery | [`Alaya.Language`](../../Alaya/Language) |
| Choice of interpreted profile | [SVR entry point](../../svr/Checker/Proofs.lean), [STLC](../../svr/Svr/Stlc/Profile.lean), [trees](../../svr/Svr/Tree/Registry.lean) and implementation laws |
| Trait selection, value projections and ownership | [SVR specifications](models.md), the [Rust declarations](../../examples/contracts) and [Lean interpretations](../../svr/Svr/Model) |
| Rust source correspondence, execution, ownership and resources | [Runtime](../../svr/Svr/Runtime), [transform](../../svr/Svr/Transform), [borrowing](../../svr/Svr/Borrow) and [effects](../../svr/Svr/Execution) |
| Cargo public contracts, return operands and verified clients | [Link verifier](../../svr/Svr/Link) and [limits crates](../../examples/limits) |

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
executable contract. [The verifier](../../svr/Svr/Link/Public.lean) chooses the
runtime laws after checking the profile and the exact public declarations.
[Trace checking](../../svr/Svr/Link/Trace.lean) receives this separate list and
compares it with actual calls and the returned operand.

There are no legacy parser modes, compatibility crates or re-export shims.
Use `#[alaya::module]` and the `proof!` and `exists!` types throughout.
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
lake env python3 scripts/books.py
```

The staged inputs and pure wire formats use Alaya's names. Execution
receipts retain SVR identifiers because their meaning depends on SVR's
source interpreters. Noel is used in the borrow experiments. Neither Rust
execution semantics nor Noel is needed by Alaya's proof language.
