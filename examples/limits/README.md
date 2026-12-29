# A provider and a client

The [provider](provider) exports the function `maximum` and, under the
`proofs` feature, [two mathematical theorems](provider/src/laws.rs).
The [client](client) imports the proof module in its
[Cargo manifest](client/Cargo.toml). It contains a
[three-input implementation](client/src/consumer.rs), a
[proof using search](client/src/proofs.rs) and an
[explicit proof](client/src/direct.rs).

Run from this directory.

```sh
cargo alaya --workspace --deny-unverified
cargo alaya build --workspace --all-features --all-targets
cargo alaya -p limit-client --example direct -F proofs --no-search
```

The example uses the standard checker and its default solver.
[Separate-compilation tests](../../tests/integration/limits) stage their
own variants, named solver and link checks. See the
[cross-crate guide](../../docs/programs/cross-crate.md) for what changes
when a provider changes its implementation or strengthens a guarantee.
