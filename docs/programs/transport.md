# Substitution and preservation under binders

In the [main proof](../../examples/laws/src/transport.rs) the substitution
lemma takes two proof values, a typing derivation and an environment
mapping. The abstraction case opens the typing derivation, extends the
mapping under the binder, applies the lemma to the smaller body, then
builds the lambda. The final `Eq::lift` changes the term and the arrow
type in that order. `transport` carries the resulting judgment across the
equality. In the beta case of preservation, the argument is transported
to the domain before constructing the singleton environment.

[TransportBook](../../svr/proofs/typing/TransportBook.lean) checks both theorems with
`Typing.cast_term`, `Typing.cast_type` and `Eq.trans` removed. It audits
the actual transitive dependencies. The `underBinder` example reduces a
term containing a free variable under another binder. `noCapture` rules
out the result that would bind that variable accidentally.

The [alternative](../../examples/laws/src/typing.rs) uses domain-specific
casts. [TypingBook](../../svr/proofs/typing/TypingBook.lean) installs its substitution and
preservation theorems. Removing either cast from the profile breaks the
proof. The [third presentation](../../svr/corpus/substitution/judgments.rs)
spells out intermediate judgments for substitution. The comparison
driver fixes the declaration and independently checks its evidence.

```sh
lake build TransportBook
cargo alaya verify comparison
```
