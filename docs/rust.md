# Write proofs in Rust

## Prove that twice an integer is even

Add the `alaya` crate to a [library](compiler.md#a-separate-cargo-target),
put this module in `src/lib.rs` and run `cargo alaya --lib --no-search`.

```rust
#[alaya::module]
pub mod parity {
    pub fn double(n: Int) -> exists!(k: Int, 2 * n == 2 * k) {
        (n, Eq::refl(2 * n))
    }
}
```

The witness is `n`. After substitution the two sides are equal by
reflexivity. The [language guide](language.md) covers proof values,
method calls, definitions and induction.

## Build a standalone proof producer

The lower-level API lets another process construct evidence for an
independent [Lean checker](proofs.md). This program emits a claim and a
certificate for the same proposition. The checker verifies the certificate.
The Rust producer itself runs outside the verified program.

Use the [workspace nightly](../rust-toolchain.toml) with edition 2024.
In the Alaya checkout the examples already have the required dependencies.
For a new crate next to the checkout, copy `rust-toolchain.toml` to its
workspace root and put the following in its `Cargo.toml`.

```toml
[dependencies]
alaya = { path = "../Alaya/crates/alaya" }
serde_json = "1"
```

Save this as `src/main.rs` and run `cargo run` from your crate.

```rust
use alaya::{Catalog, Claim, goal, logic, prove};

#[logic]
fn even(n: Int) -> Prop {
    exists(|k: Int| n == 2 * k)
}

#[goal(definitions(even))]
fn statement(n: Int) -> Prop {
    even(2 * n)
}

fn main() -> alaya::Result<()> {
    let claim = Claim::from(statement()?).with(even()?);
    let proof = prove(&Catalog::standard(), &claim, |p| {
        let n = p.intro_named("n")?;
        p.witness(n)?;
        p.refl()
    })?;
    println!("{}", serde_json::to_string(&claim).unwrap());
    println!("{}", serde_json::to_string(&proof).unwrap());
    Ok(())
}
```

The first line of output is the claim, the second the certificate. To
replay them, run the following in your crate and then in the Alaya checkout.

```sh
cargo run --quiet > /tmp/alaya-pair.jsonl
head -n 1 /tmp/alaya-pair.jsonl > /tmp/alaya-claim.json
tail -n 1 /tmp/alaya-pair.jsonl > /tmp/alaya-proof.json
cd ../Alaya
lake -d experiments/proof-strategies exe alaya-check /tmp/alaya-claim.json /tmp/alaya-proof.json
```

The example declares the statement separately so the body can be changed
without changing the requested proposition. In a verifier, keep your own
copy of the claim or [write it directly in Lean](../tests/lean/AlayaTest/ModelReplay.lean).
The checker gives `even` its meaning by checking the formula in the claim.
It takes no callback from Rust.

### What the attributes generate

| Source | Calling the generated function yields |
| --- | --- |
| `#[logic] fn f(x: T) -> U { e }` | A `Result<Definition>` containing the mathematical body. |
| `#[goal] fn f(x: T) -> Prop { p }` | A `Result<Theorem>` describing a statement. |

The generated functions take **no arguments**. The parameters in source
become symbolic binders. The signature uses `Int` and `Nat` for mathematical
numbers, `Bool` for data and `Prop` for propositions. A `#[logic]` factory returns a checked descriptor
when called. List the definitions it uses in dependency order, as in
`#[goal(definitions(even))]`. The same list is available on
[proof modules](language.md#name-a-predicate). The attribute takes Rust paths to factories.
Expressions refer to the catalog names of those definitions. The claim
still needs their bodies so the independent checker can interpret them.
The default ID is the function name. For `#[logic(id = "my_module.even")]`
use `my_module::even` in a formula, or `even` if unambiguous.

These attributes capture syntax. Calling a factory parses its arguments,
result and body against the actual catalog. A missing name, an invalid
machine integer type or a mismatch such as `Int == Nat` returns an error.
A [proof module](language.md) uses the same resolver for every formula.
A scoped variable takes precedence over a registered symbol. Qualify
ambiguous names explicitly, for example `List::map`.

The macros also support simple function types, generics, typed closures
and explicit type arguments on library constants. The examples use
`#[goal(catalog = catalog)]` for a [custom datatype](../experiments/proof-strategies/src/expressions.rs).
The macro accepts a fragment of Rust syntax. Use an annotated binder
such as `|x: A|`, a literal suffix such as `1i64` when needed to select
`Int`, or a qualified operation when a numeric type is unclear. Literal
suffixes select how to encode constants. Arithmetic in the resulting
formula is mathematical. Negative integer literals and reversed comparisons
such as `n >= -1` use the same encoding in goals and proof parameters.

The default features are `language` for proof functions and `spec` for
[models and trait contracts](programs/models.md). Both include `syntax`.
With `default-features = false`, enable just `syntax` for mathematical
descriptors or keep all features off for typed builders, tactics and
the certificate API. The public crate never links to rustc internals.

### Embed mathematical expressions in another Rust macro

An attribute macro that already has a `syn::Signature` and `syn::Expr`
can call [`Profile::definition_ast`](../crates/alaya-elab/src/math.rs). Pass a
profile with the same catalog as the consumer. Use `declare_signature`
to typecheck a clause against a member whose definition will be selected
later. Registering a signature adds no theorem. The consumer must supply
each selected definition and check the clause against those definitions.
The [member test](../crates/alaya/tests/math.rs) exercises both stages.

When the catalog is known during expansion,
[`quote_definition`](../crates/alaya-elab/src/math/emit.rs) emits Rust constructors
for the typed definition. Only the macro host needs the `syntax` feature.
The generated application can use the core data types. A dynamic catalog
such as the one in `#[goal(catalog = catalog)]` becomes available when the
descriptor is requested. Its macro captures the header and leaves the
mathematical arguments and body for the same reader at that point.

## Check the steps of an authored proof

A Rust procedure can compute any certificate it likes. To check intermediate
assertions, scope and each branch of a proof, use a [proof module](language.md).
It gives the planner a fixed program before any search runs. A custom
procedure such as [strip_zeros](../experiments/proof-strategies/src/surface.rs) can still
discharge a goal via the solver interface.

## Work directly with the proof context

Call `alaya::prove(&catalog, &claim, |p| { ... })` to use the same
elaborator without a proof attribute. Keep the `Local` returned by
`intro_named` or the `Fact` returned by `assume_named`. They retain
their meaning as you introduce other binders. They cannot be reused
outside their scopes.

| Task | Operations |
| --- | --- |
| Inspect the current obligation | `goal`, `locals`, `facts`, `raw_goal` |
| Try an alternative and roll back on error | `attempt` |
| Use a fact or reduce a goal to a premise | `assumption`, `exact`, `apply` |
| Specialize forward, then prove any premises | `invoke` retains the premises, `derive` solves them |
| Construct or open a witness | `witness`, explicit `unfold` and `exists`, `obtain` |
| Explain a step | `have`, `show`, `lemma`, `calc` |
| Change a subexpression | `candidates`, `rewrite_nth` (starting at 1), `rev`, `simplify` |
| Finish by equality or bounded search | `refl`, `congr`, `simp`, `using`, `auto` |
| Prove each case | `both`, `cases`, `split_by`, `induction`, `induction_by` |

An error includes the goal, context, branch path and a source location.
If matching cannot infer an argument, supply it with `invoke`. If a rule is
unavailable, check the verifier's selected library and the claim's
allowlist. Changing the producer's catalog alone cannot authorize a rule.

See [the proof style comparison](styles.md) for more examples and
[the semantics of proof blocks](obligations.md) for what a certificate
can establish about the source.
