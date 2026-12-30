# Substitution in a mathematical expression

The [Rust proof](../../examples/laws/src/substitution_law.rs) splits the
mathematical argument at the variable case. Its private lemma
`eval_with` takes a pointwise premise

```rust
variables: fn(i: Nat) -> proof!(eval(s(i), env) == mapped(i))
```

and proves `eval(subst(s, e), env) == eval(e, mapped)` by induction.
The variable branch uses `variables(i)`. An addition or multiplication
passes the very same premise on to **both** smaller trees. The public
theorem supplies the function `|i| eval(s(i), env)` and proves the
premise by beta conversion.

[The profile](../../examples/laws/lean/Laws/Transform/Law.lean) authorizes the constructor
equations, induction, cut and equality transitivity.
[The source checks](../../tests/integration/laws/books.py) regenerate the
[program](../../tests/integration/laws/expressions/substitution_law/program.json) and its
[canonical evidence](../../tests/integration/laws/expressions/substitution_law/proof.rs). The public
theorem cannot refer to a private helper before that helper is checked.
Removing the variable equation also prevents review.

```sh
cargo alaya --manifest-path examples/laws/Cargo.toml --lib --module substitution --locked
```
