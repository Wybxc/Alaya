# Write proofs in Rust

Use the `alaya` crate to describe a statement, try a proof and export the
evidence. Only the last step, [checking the proof in Lean](proofs.md),
establishes the theorem. The Lean checker runs without Cargo.

## Prove that twice an integer is even

Use a current stable Rust toolchain with edition 2024. In the Alaya
checkout the examples already have the required dependencies. For a new
crate next to the checkout, put the following in its `Cargo.toml`.

```toml
[dependencies]
alaya = { path = "../Alaya/rust/alaya" }
serde_json = "1"
```

Save this as `src/main.rs` and run `cargo run` from your crate.

```rust
use alaya::{Catalog, Claim, logic, theorem};

#[logic]
fn even(n: Int) -> Prop {
    exists(|k: Int| n == 2 * k)
}

#[theorem]
fn statement(n: Int) -> Prop {
    even(2 * n)
}

#[theorem]
#[ensures(even(2 * n))]
fn double_is_even(n: Int) {
    witness(n);
}

fn main() -> alaya::Result<()> {
    let claim = Claim::from(statement()?).with(even()?);
    let proof = double_is_even()?.prove(&Catalog::standard(), &claim)?;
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
lake exe alaya-check /tmp/alaya-claim.json /tmp/alaya-proof.json
```

The example declares the statement separately so the body can be changed
without changing the requested proposition. In a verifier, keep your own
copy of the claim or [write it directly in Lean](../AlayaTest/ModelReplay.lean).
The checker gives `even` its meaning by checking the formula in the claim.
It takes no callback from Rust.

### What the attributes generate

| Source | Calling the generated function yields |
| --- | --- |
| `#[logic] fn f(x: T) -> U { e }` | A `Result<Definition>` containing the mathematical body. |
| `#[theorem] fn f(x: T) -> Prop { p }` | A `Result<Theorem>` describing a statement. |
| `#[theorem]` with `#[ensures(...)]` | A `Result<ProofProgram>` with a statement and proof procedure. |

The generated functions take **no arguments**. The parameters in source
become symbolic binders. The signature uses `Int` and `Nat` for mathematical
numbers, `Bool` for data and `Prop` for propositions. A named `#[logic]`
function used by a proof must appear in the claim's definitions, in
dependency order. The default ID is the function name. Use
`#[logic(id = "my_module.even")]` for a stable qualified ID. Ordinary Rust
paths such as `self::even` resolve to descriptor factories. A qualified
library symbol such as `List::map` refers to an entry in the catalog.

The macros also support simple function types, generics, typed closures
and explicit type arguments on library constants. The examples use
`#[theorem(catalog = catalog)]` for a [custom datatype](../rust/client/src/expressions.rs).
The macro accepts a fragment of Rust syntax. Use an annotated binder
such as `|x: A|`, a literal suffix such as `1i64` when needed to select
`Int`, or a qualified operation when a numeric type is unclear. Literal
suffixes select how to encode constants. Arithmetic in the resulting
formula is mathematical.

## Choose what a reader should see

```rust
use alaya::{Catalog, theorem};

#[theorem]
#[ensures((xs ++ ys) ++ zs == xs ++ (ys ++ zs))]
fn assoc<A>(xs: List<A>, ys: List<A>, zs: List<A>) {
    match xs {
        Nil => {}
        Cons(x, tail) => {
            calc! {
                ((x :: tail) ++ ys) ++ zs
                == x :: ((tail ++ ys) ++ zs)
                == x :: (tail ++ (ys ++ zs)) by assoc(tail, ys, zs)
                == (x :: tail) ++ (ys ++ zs)
            }
        }
    }
}

fn main() -> alaya::Result<()> {
    let proof = assoc()?;
    let claim = proof.claim().using(&[
        "List.induction", "List.nil_append", "List.cons_append"
    ]);
    proof.prove(&Catalog::standard(), &claim)?;
    Ok(())
}
```

The empty branch asks default automation to solve the base case. Within
the step, `assoc(tail, ys, zs)` instantiates the induction hypothesis.
Recursion on the original list is rejected. Both branches must close.
The surface language currently accepts top-level induction on a list
parameter. Use `induction_by` with a registered elimination theorem for a
different datatype.

Use `++` and `x :: xs` in attribute and proof-macro token trees. In ordinary
Rust expression positions use `append(xs, ys)` and `cons(x, xs)`.
The [other versions](../rust/client/src/surface.rs) replace the calculation
with a single recursive call or name an intermediate fact with `have!`.

- `assert!(P)` asks the current procedure to prove a local obligation.
  `have! { h: P by ... }` gives the resulting fact a name.
- `show! { P using [h, List::cons_append] }` checks the current goal and
  limits that search to the selected facts. `using` permits a fact. It
  does not force the proof to depend on it.
- `#[requires(P)]` adds a premise. Multiple postconditions are conjoined.
  A theorem returning a mathematical value expresses existence. Its tail
  expression supplies the witness. An integer comparison in a final
  `if` uses a covering theorem to check both branches.
- A local `let` abbreviates a mathematical expression. To use an existential
  fact, open its witness in a [scoped continuation](../rust/client/src/context.rs)
  with `obtain`. A proof of existence gives no executable return value.

## Call your own Rust procedure

```rust
use alaya::{Catalog, ProofResult, Tactic, theorem};

fn strip_zeros(p: &mut Tactic) -> ProofResult<()> {
    while !p.candidates("Nat.add_zero")?.is_empty() {
        p.rewrite("Nat.add_zero")?;
    }
    p.refl()
}

#[theorem]
#[ensures((x + 0) + 0 == x)]
fn drop_zeros(x: Nat) {
    show! { (x + 0) + 0 == x by tactic(strip_zeros) }
}

fn main() -> alaya::Result<()> {
    let proof = drop_zeros()?;
    let claim = proof.claim().using(&["Nat.add_zero"]);
    proof.prove(&Catalog::standard(), &claim)?;
    Ok(())
}
```

The `while` loop runs on a concrete representation of a goal. This solver
terminates because each rewrite removes an addition. You can replace it
with a different search procedure without changing the checker. A proof producer
has ordinary Rust process privileges. Run it in an appropriate environment
even when you intend to verify its output independently.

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
