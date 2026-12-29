# Substitution and preservation under binders

In the [main proof](../../examples/laws/src/transport.rs) the substitution
lemma takes two proof values, a typing derivation and an environment
mapping. The abstraction case opens the typing derivation, extends the
mapping under the binder, applies the lemma to the smaller body, then
builds the lambda. The final `lam.rewrite(Tm::sub_abs(), arrow)` changes
the term and the arrow type in that order. The expected typing judgment
determines the arguments of `sub_abs`. In the beta case of preservation
`hf.rewrite(redex)` exposes the abstraction and `hx.rewrite(domain_eq)`
changes the domain before constructing the singleton environment.

All nine [rewrites](../language.md#rewrite-a-proof-value) elaborate to the
same explicit evidence as the former hand-written transports. This
includes the two symmetries in the beta branch. The elaborator selects
no extra theorem.

[TransportBook](../../validation/proofs/typing/TransportBook.lean) checks both theorems with
`Typing.cast_term`, `Typing.cast_type` and `Eq.trans` removed. It audits
the actual transitive dependencies. The `underBinder` example reduces a
term containing a free variable under another binder. `noCapture` rules
out the result that would bind that variable accidentally.

The [alternative](../../examples/laws/src/typing.rs) uses domain-specific
casts. [TypingBook](../../validation/proofs/typing/TypingBook.lean) installs its substitution and
preservation theorems. Removing either cast from the profile breaks the
proof. The [third presentation](../../validation/corpus/substitution/judgments.rs)
spells out intermediate judgments for substitution. The comparison
driver fixes the declaration and independently checks its evidence.

```sh
cargo alaya -p laws --module transport::lambda --no-search
lake build TransportBook
cargo alaya verify comparison
```
