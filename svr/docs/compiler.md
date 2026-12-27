# Where Rust syntax and compiler information meet

The host parses a Rust crate, including its configuration, modules and macros.
The verification language needs both its original ghost expressions and
the identities of the Rust declarations that remain after expansion.

| Input | Owner | Result |
| --- | --- | --- |
| Proof module, `proof!` and `exists!` | [Alaya language](https://github.com/Wybxc/Alaya/tree/main/rust/alaya/src/language) | A scoped proof program with explicit obligations |
| `#[model]`, `#[predicate]` and `#[spec]` | [Specification macros](../crates/spec-macros/src) | Trait signatures, resource descriptions, mathematical bodies and executable methods |
| Mathematical names, binders, operators and applications | [Alaya math](https://github.com/Wybxc/Alaya/blob/main/rust/alaya/src/math.rs) | Types and terms in the chosen catalog |
| Concrete types, trait dispatch, calls and return operands | [Compiler adapter](../compiler/driver.rs) | A comparison of typed Rust bindings with the selected declarations |
| Meaning and proof | [Lean interpreters](../Svr/Model) | Theorems about the checked fragments and the linked implementations |

The current notation fits Rust items, attributes and macro inputs.
[Procedural macros](https://doc.rust-lang.org/reference/procedural-macros.html)
receive token streams and can erase verification-only code. Parsing the
crate root misses external modules. After type checking the original
ghost bodies may have disappeared. The compiler adapter uses
[`after_analysis`](https://doc.rust-lang.org/nightly/nightly-rustc/rustc_driver_impl/trait.Callbacks.html)
for executable bindings. The macros preserve the logical content for Alaya.
A new operator outside a macro would still need to pass Rust's parser.

## Run the compiler check

The Rust compiler's internal APIs change across versions. The separate
[workflow](../.github/workflows/compiler.yml) uses the matching
[compiler libraries](https://doc.rust-lang.org/unstable-book/language-features/rustc-private.html)
when its inputs change.

```sh
rustup toolchain install nightly-2026-12-17 --profile minimal --component rustc-dev,llvm-tools
bash scripts/verify.sh compiler
```

The [runner](../scripts/compiler.py) checks the full compiler commit,
including when the installed `nightly` already matches. It sets
`RUSTC_WORKSPACE_WRAPPER` for a single Cargo invocation and caches artifacts
in `out/compiler`. The regular Rust and Lean targets keep their existing
toolchains. The new invocation uses the nightly configuration of the same
sources. Equality of different compilers' code generation is outside this check.

* For each field of the [typed registry](../crates/spec/src/lib.rs), find
  the concrete `T` of `Declaration<T>`. Ask rustc to normalize
  `<T as Model>::Value`, including generic pairs, boxes and mutable loans.
  Check both the source type and the sort in the reviewed input.
* For each concrete specification implementation resolve the trait method
  with `Instance::try_resolve`. Confirm that it selects the defining item.
  For each forwarding method follow copies, moves and mutable reborrows in
  structured MIR. Check the arguments in order and follow the result
  to the return place. Reject indirect calls, transformations, extra
  control flow and ambiguous exports.
* Resolve the public export by the actual callee's `DefId`. Compare the
  trait, type, method, signature and public target against the same
  [method declarations](../fixtures/selectors.json) that Lean reads.
  Both providers must agree on the public contracts. Only the implementation
  behind `svr_borrow::larger_mut` changes. See `out/compiler/safe.tsv`
  and `out/compiler/raw.tsv` after a successful check. Session-local
  identifiers never cross the compiler boundary.
* Swap the `i32` and `i64` requests in an isolated copy. Rust still
  compiles and the model JSON is unchanged. Both widths map to `Int`.
  A successful check must reject both incorrect Rust types.

This adapter checks the currently supported direct wrappers. It grants
no permission to call a function and supplies no proof of its behavior.
The [source projections](runtime.md), [resource model](borrowing.md)
and [link checks](cross-crate.md) remain independent obligations.
