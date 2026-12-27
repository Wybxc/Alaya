# One proof language across two repositories

Cargo and Lake use the same revision of
[Alaya](https://github.com/Wybxc/Alaya/tree/dd024b4b725f8b2d96759e71686995bbd68614c5).
[The pin check](../scripts/check_pins.py) compares the manifest, the Lake
checkout, the Cargo declarations and both resolved Rust packages. Update
both manifests and lockfiles in one change.

| Layer | Owner and implementation |
| --- | --- |
| Mathematical definitions and goal descriptors | Alaya's [`logic` and `goal` attributes](https://github.com/Wybxc/Alaya/tree/main/rust/alaya-macros) |
| Rust module capture, name resolution, inference, scoped proof programs | [`alaya::language`](https://github.com/Wybxc/Alaya/tree/main/rust/alaya/src/language) |
| Generic tactics, solver requests, cache keys, certificates and quotation | [Alaya Rust API](https://github.com/Wybxc/Alaya/blob/main/docs/rust.md) |
| Permissions, obligation generation, independent review and exact source recovery | [`Alaya.Language`](https://github.com/Wybxc/Alaya/tree/main/Alaya/Language) |
| Choice of interpreted profile | [SVR entry point](../ProofMain.lean), [STLC](../Svr/Stlc/Profile.lean), [trees](../Svr/Tree/Registry.lean) and implementation laws |
| Trait selection, value projections and ownership | [SVR specifications](models.md), the [Rust declarations](../crates/spec) and [Lean interpretations](../Svr/Model) |
| Rust source correspondence, execution, ownership and resources | [Runtime](../Svr/Runtime), [transform](../Svr/Transform), [borrowing](../Svr/Borrow) and [effects](../Svr/Proof) |
| Cargo public contracts, return operands and verified clients | [Link verifier](../Svr/Link) and [limits crates](../crates/limits) |

## Author model

A declaration accepts mathematical inputs followed by evidence. The result
is a proof value. Ordinary Rust-looking bindings and expressions introduce,
transform and return evidence. An existential package can be forwarded
without inventing a witness, or unpacked in a continuation valid for every
result. The [explicit client](../crates/limit-client/src/direct.rs) passes
proofs directly. Its [search-assisted counterpart](../crates/limit-client/src/proofs.rs)
uses `auto()` at specific argument positions under the same convention.

The shared [header](https://github.com/Wybxc/Alaya/blob/main/Alaya/Language/Interface.lean)
has one list of laws. The producer cannot mark its own proof as an
executable contract. [The verifier](../Svr/Link/Public.lean) chooses the
runtime laws after checking the profile and the exact public declarations.
[Trace checking](../Svr/Link/Trace.lean) receives this separate list and
compares it with actual calls and the returned operand.

There are no legacy parser modes, compatibility crates or re-export shims.
Use `#[alaya::module]` and the `proof!` and `exists!` types throughout.
Use `#[logic]` to define predicates, as in [the public API](../crates/limits/src/verification.rs).
The verifier chooses what those predicates mean. The Rust strategy
`Bounds` may propose certificates. It cannot change the chosen library.

A Rust method contract binds a return value or field to a particular
execution. The [trait front end](../crates/spec-macros/src/specification.rs)
selects the ghost member definitions and translates place observations into
mathematical arguments. Alaya elaborates those arguments and definitions
with the same resolver used by proofs. The method contract adds no second
calling convention for proof functions.

## Reproducing the boundary

```sh
lake build svr-proof
cargo build --locked -p alaya -p svr-examples
python3 scripts/check_pins.py
lake env python3 scripts/books.py
```

The staged inputs and pure wire formats use Alaya's names. Execution
receipts retain SVR identifiers because their meaning depends on SVR's
source interpreters. Noel is used in the borrow experiments. Neither Rust
execution semantics nor Noel is needed by Alaya's proof language.
