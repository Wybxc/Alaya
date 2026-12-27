# Writing a checked proof module

Use the `alaya` crate with its default `language` feature and put one inline module in its
own file. Import `Alaya.Language` in Lean to use the independent reviewer.
The [sample book](../rust/alaya/tests/books/values.rs) starts with
an equality proof.

```rust
#[alaya::module]
pub mod compare {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        ab.trans(bc)
    }
}
```

The macro captures the source in `compare::BOOK`. Call
`BOOK.lower(&profile, &imports)` to build the program. Supply a verifier-owned
profile, linked declarations and a fixed expected law to the reviewer.
The host can implement `Solver::propose`. A cache hit is another proposal.
The Lean planner still checks each obligation, including unused assertions.
The existing `alaya` crate provides `#[logic]`, low-level strategies and
certificates without requiring this front end.

## One calling convention

Mathematical arguments come first, then evidence in declaration order.
A function returns one proof value. A block exports its result. Local
lemmas, branch assumptions and unpacked witnesses stay in scope only for
their continuations. Write an explicit `auto()` for a search hole. Equality
methods `.symm()`, `.trans(rhs)` and `.congr(arg)` expand to the corresponding
`Eq` primitive, with the receiver first. Use `calc!` for registered relations.
Ill-shaped methods fail during lowering. A wrong middle term, a forbidden
rule or a missing discharge fails independent review.

A named premise makes it possible to tell two proofs of the same
proposition apart. A caller can use a whole existential package, or
open it locally with `let (x, hx) = found;`. The continuation must work
for every such `x`. This gives a logical witness without choosing any
runtime value. Likewise `h: proof!(Or(p, q))` can be returned unchanged.
Use `assert!(p, evidence);` for a mandatory check and `let h = evidence;`
to name a reusable fact. Both must pass review even when the final
expression ignores them.

`#[using(...)]` narrows the available facts and rules. `#[by(name)]`
selects a solver for holes. The evidence file never supplies the authority
to install a rule. The verifier must select the expected statement and
library independently. For ordinary source the reviewed input is the
lowered book. For canonical generated functions `check-function` also
checks the text and any supplied lowering against the fixed specification.

## What is proved

For a representable, linked pure specification and an accepted derivation,
[function_complete](../Alaya/Language/Acceptance.lean) relates validation
to direct review and the remaining publication checks.
[relative_complete](../Alaya/Language/Surface/Function.lean) constructs
canonical Rust source, recovers the ordered permissions and quoted proof,
and reconciles a proposed lowering. This explicit subset includes
`by_contract!` for an entire derivation. Neither completeness of ordinary
statements alone nor correctness of arbitrary Rust execution follows.
The Lean reader covers canonical text. The wider syn grammar produces
untrusted input. The library has no dependency on SVR or Noel.

Use `lake build alaya-proof` and `cargo build --locked -p alaya` for the
[standalone example](../README.md#try-a-proof). The executable can also
emit obligations with `plan BOOK.json`. Feed them to `alaya-solve` and
run `check BOOK.json EVIDENCE.json` to replay in a fresh process.
`alaya-quote` translates named evidence between the wire format and Rust.
The solver and the verifier need no shared memory or process state.
