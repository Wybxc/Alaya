# Alaya in context

## If you use Verus

The closest comparison is a [Verus specification function](https://verus-lang.github.io/verus/guide/spec_functions.html).
Both approaches let you express pure mathematical functions and reason
about them. Verus also represents program verification obligations in
[VIR](https://github.com/verus-lang/verus/blob/main/source/vir/src/lib.rs).
Alaya works independently of the Rust compiler.

### From a Verus specification to Alaya

| In Verus | In Alaya | Where the correspondence ends |
| --- | --- | --- |
| Generic `spec fn` | [`SpecFn` and `Definition`](../Alaya/Spec/Definition.lean) | Alaya takes explicit type arguments. It has no Rust trait resolution. |
| [Spec closures](https://verus-lang.github.io/verus/guide/spec_closures.html) | Arrow types, lambdas and applications | A closure can capture bound values. There is no model of mutable captures. |
| Logical predicates and quantifiers | `Ty.prop` and [HOL](../Alaya/Library/HOL.lean) | A boolean value and a proposition have separate types. |
| Conditionals, constructor patterns | [`Equations`](../Alaya/Spec/Equations.lean) with a cases operator | One layer of exhaustive constructor patterns. No guards. |
| [Recursion and termination](https://verus-lang.github.io/verus/guide/recursion.html) | Equations using a registered fold | Direct structural calls with unchanged type arguments. General decreasing measures and mutual recursion are unsupported. |
| [Function body visibility](https://verus-lang.github.io/verus/guide/reference-spec-signature.html) | A library can share a signature, facts and selected definitions separately. | No module-level enforcement of visibility. |
| [Opacity and unfolding](https://verus-lang.github.io/verus/guide/opaque.html) | `Transparency` and `Library.unfoldCall` | One explicit expansion at the head of the term. The separate β-reduction budget counts lambda applications. |
| `uninterp` | A declaration in a `Signature` | Reasoning can quantify over interpretations. A concrete denotation requires an implementation. |
| `recommends`, choice and solver triggers | No direct general counterpart | These concern diagnostics, witness selection and solver behavior respectively. |

The [tree example](../validation/lean/Validation/Math/Definitions.lean) illustrates the
recursion boundary. A user can write a recursive call on each child in a
branch. Lowering replaces those calls with values supplied by the fold.
A branch that also needs the original children would require a different
eliminator.

### From Alaya back to Verus

These parts of Alaya serve different purposes in a verification tool.

| Alaya feature | Closest counterpart or use in Verus |
| --- | --- |
| `Raw`, `Checked`, `Term` | A client constructs syntax and Alaya checks it. VIR-AST and VIR-SST instead separate stages of program translation. |
| `Interpretation` and `denote` | Give a mathematical meaning to a specification. Alaya exposes this meaning as a Lean value for each interpretation. |
| `Embedding`, `Compatible`, `Fact.lift` | Reuse results across modules. Alaya requires explicit agreement of the interpretations. |
| `Fact` | A lemma about a specification, often expressed with a [proof function](https://verus-lang.github.io/verus/guide/spec_vs_proof.html) in Verus. |
| `Certificate`, `replay`, `Evidence` | Check one existing fact against a closed target. |
| `Proof.Claim`, `Proof.Certificate`, `Proof.validate` | Verus normally generates solver queries through AIR. Alaya checks a scoped derivation against a separate target and submits a generated theorem to Lean. |

For example, the definition of tree size and the theorem about the size of
a node are separate objects. A verifier can expose the latter as a rule.
A Rust client can then instantiate it and rewrite at an occurrence in the
[scoped protocol](protocol.md).

## If you use MirrorCore

[MirrorCore](https://github.com/gmalecha/mirror-core) provides an extensible
lambda calculus and Rtac, a language for reflective proof automation in Coq.
The [Rtac paper by Malecha and Bengtson](https://researcher.itu.dk/ws/files/81631209/rtac_esop16.pdf)
explains how verified tactics compose.

| Question | MirrorCore | Alaya |
| --- | --- | --- |
| How are domain symbols supplied? | [Symbol interfaces](https://github.com/gmalecha/mirror-core/blob/master/theories/SymI.v) | A signature and interpretation paired by a library |
| How can a tool inspect expressions? | [Lambda syntax](https://github.com/gmalecha/mirror-core/blob/master/theories/Lambda/ExprCore.v) includes ordinary and unification variables | Raw input plus intrinsically typed terms. Pattern holes live in a separate matcher. |
| What gives a term meaning? | [`exprD`](https://github.com/gmalecha/mirror-core/blob/master/theories/ExprI.v) can fail for an ill-typed expression | `denote` is total on checked terms under a supplied interpretation. |
| Who manages subgoals? | [Rtac](https://github.com/gmalecha/mirror-core/blob/master/theories/RTac/Core.v) represents residual obligations, contexts and substitutions | The client manages proof search. Each Alaya replay request fixes a single target. |

This distinction matters for shared witnesses. For example, proving
`∃ x : Nat, x = 0 ∧ x = 1` would require one value satisfying both equations.
Checking two unrelated requests about different numbers cannot establish
that existential statement.

Gregory Malecha's [doctoral thesis](https://adam.chlipala.net/theses/gmalecha.pdf)
develops open semantic reflection. Useful starting points include
[the denotation function](https://adam.chlipala.net/theses/gmalecha.pdf#page=49),
[reification](https://adam.chlipala.net/theses/gmalecha.pdf#page=107)
and [the structure of goals](https://adam.chlipala.net/theses/gmalecha.pdf#page=143).
Alaya uses `quote%` and `unquote%` for the two code conversions and reserves
`denote` for interpretation. See also [MetaCoq's quotation and unquotation operations](https://par.nsf.gov/servlets/purl/10076453#page=8).

## Further reading

- [Kaliszyk, Sutcliffe and Rabe on TH1](https://ceur-ws.org/Vol-1635/paper-05.pdf)
  introduce higher-order syntax with rank-1 polymorphism. Alaya has its own
  [exchange format](wire.md).
- [Allais and colleagues](https://arxiv.org/abs/2001.11001) study syntax
  indexed by scope and type, including renaming and substitution under binders.
- [Myreen](https://www.cl.cam.ac.uk/~mom22/itp12-embeddings.pdf) describes
  proof-certified conversion between deep and shallow embeddings. Compare
  Alaya's [per-expression correspondence evidence](reflection.md).
