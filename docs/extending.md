# Extending Alaya

Pick the smallest boundary that owns the change. A new library can live
entirely in a downstream project. Changes to proof instructions or to the
execution model need a corresponding change in the independent checker.

| Goal | Start with | Check |
| --- | --- | --- |
| Express a proof more concisely | [Rust evidence parser](../crates/alaya-elab/src/language/evidence/parse.rs) | Replay with `--no-search` and compare the emitted steps |
| Add a theorem or an inference rule to one library | [Guide to a project-owned basis](modules.md) | Remove the rule and try the same proof |
| Introduce a mathematical type | [Tree model and induction principle](../examples/search-tree/TreeOrder.lean) | Prove and import a law in another crate |
| Support another Rust instruction | [MIR lowering](../crates/cargo-alaya/src/rust/mir.rs), [execution](../Svr/Semantics/Step.lean) and [VC soundness](../Svr/VC/Soundness.lean) | Show correspondence and reject a changed implementation |
| Study a property of the verifier | [Metatheory](../Alaya/Language/Metatheory.lean) | Build that module and audit the theorem's axioms |

## Add a proof expression

The [module attribute](../crates/alaya-macros/src/lib.rs) preserves the Rust
tokens. Ordinary authored expressions are elaborated by `alaya-elab`. A
new spelling can often produce existing proof instructions. For example,
[`.rewrite`](../crates/alaya-elab/src/language/evidence/parse/congruence.rs)
infers orientation and congruence and emits ordinary evidence. Inspect
the [placement algorithm](../crates/alaya-elab/src/language/evidence/parse/placement.rs)
for argument inference. Test ambiguous, missing and surplus operands as
well as successful use. [The STLC proof](../examples/laws/src/transport.rs)
is a useful stress test.

For a genuinely new instruction, first give its rule and semantics in
[Alaya.Proof](../Alaya/Proof) and check how it affects authorization.
Update the [evidence grammar](../Alaya/Evidence/Expression.lean), its
[quotation](../Alaya/Evidence/Quotation.lean) and the Rust and Lean codecs
together. The independent [canonical reader](../Alaya/Language/Surface)
covers explicit evidence and generated functions. Its round-trip theorem
has a [specific scope](programs/completeness.md).

## Add a rule or mathematical type

For a proved lemma, write a `pub fn` in `#[alaya::module]`. A mathematical
definition uses `#[alaya::logic]` and the consuming module's `definitions`.
Use `cargo alaya build` to publish these declarations with their proofs.
For a private abbreviation, put `#[logic] fn` inside a proof module or
block. [Local expansion](../crates/alaya-elab/src/math/local.rs) runs
before publishing any statement. [Mathematical methods](../crates/alaya-elab/src/logic/methods.rs)
resolve by the receiver sort and use the catalog's existing signatures.

If a new primitive needs a native interpretation, give it a typed entry
in the project's Lean library. Add a native theorem with `rule%` and
choose its permissions in the [basis](../Alaya/Language/Basis.lean).
A new carrier also needs a `TypeDecl` and `TypeInterp`. For induction,
supply a `Family` identifying the eliminator and recursive fields.
Use `Cover` for an inversion with named alternatives. The
[search-tree project](../examples/search-tree) registers these through a
Cargo manifest and an ordinary Lake executable. Only the selected host
provides native bindings. A certificate cannot install its own rule.

## Add a program semantics

Start with the observable operations, results and faults. For a new Rust
instruction, extend [the syntax](../Svr/Rust/CFG.lean), the
[decoder](../Svr/Verification/Input.lean) and the [machine step](../Svr/Semantics/Step.lean).
Use [LifetimeLogic](../LifetimeLogic/Protocol.lean) for new loan operations.
Define the [VC](../Svr/VC/Rules.lean) and prove [soundness](../Svr/VC/Soundness.lean)
for all its successors. A planner can propose new rows only when the checker
can validate them against the submitted CFG.

Extend the [compiler reader](../crates/cargo-alaya/src/rust) to accept the
corresponding MIR. Test a supported body and a mutation violating the
contract. Use the [release comparison](testing.md) to exercise lowering
against Rust results across a small input domain.

General resource and frame rules belong in [`Svr.Logic`](../Svr/Logic).
New [examples](../examples) use `cargo alaya verify examples`.
Put additional models, exporters, fixed compiler comparisons and regression
cases in [validation](../validation). The public checker requires no changes
when another package starts using an existing operation.

## Follow an obligation in Lean

Import `Alaya.Language` for verification and linking.
`Alaya.Language.Cli` adds the command-line protocol. The declaration
namespaces remain stable across these implementation directories.

1. [IR](../Alaya/Language/IR.lean) and [Signature](../Alaya/Language/Signature.lean)
   describe the proof program and its public statement.
2. [Planning](../Alaya/Language/Planning) derives the obligations for
   branches, calls and calculations.
3. [Evidence](../Alaya/Language/Evidence) separates supplied proofs from
   holes and checks the scope of replacements.
4. [Checking](../Alaya/Language/Checking) independently accounts for
   the author's requirements, checks the certificates and installs the
   kernel declarations. [Linking](../Alaya/Language/Linking) validates public
   declarations and the dependency graph before making rules available.
5. [Surface](../Alaya/Language/Surface) implements canonical evidence and
   full-function rendering, parsing and reconciliation.

Use `import Alaya.Language.Metatheory` separately for proofs about
[placement and elaboration](../Alaya/Language/Metatheory/Elaboration),
[editing](../Alaya/Language/Metatheory/Editing),
[replay](../Alaya/Language/Metatheory/Review.lean) and
[relative completeness](../Alaya/Language/Metatheory/Completeness.lean).
Local invariants used to implement a check stay beside that check.

```sh
lake build alaya-proof
lake build Alaya.Language.Metatheory
cargo alaya verify proofs
cargo alaya verify extended
```
