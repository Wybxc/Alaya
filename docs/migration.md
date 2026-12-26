# Shared proof infrastructure

Alaya owns reusable proof programming over its open logic. Self-verified
Rust owns Rust source linkage, execution evidence, resource semantics,
compilation of author programs, and the independent review of a fixed
program. No Rust program semantics, MIR tooling or Noel dependency is
required by the Alaya modules in this migration.

## Baselines

* The initial Alaya revision was [6c468c6](https://github.com/Wybxc/Alaya/tree/6c468c61cc2d0c6c1a52ce9357e0786f6155eeb3).
  The independent [037cbd1](https://github.com/Wybxc/Alaya/commit/037cbd12ce10027573389f59821a5b7925a680f5)
  proves `Library.unfoldCall_sound` under signature validity.
* SVR [6485836](https://github.com/Wybxc/self-verified-rust/commit/648583648af1a38552afc178ffafa03d956de3f1)
  is the baseline with composable proof blocks, named branch assumptions
  and separate bindings for logical witnesses and facts. It includes the
  four-way replacement test and the framed provider replacement theorem.

## Evidence

[Alaya d5669af](https://github.com/Wybxc/Alaya/tree/d5669afc08ba2e37ddda16f6ae09466c3cdddc9c/Alaya/Evidence)
is the first version containing the following optional modules.

| Earlier SVR import | Canonical Alaya import | Responsibility |
| --- | --- | --- |
| `Svr.Proof.Expression` | `Alaya.Evidence.Expression` | Named scopes, heads, child references and deterministic elaboration |
| `Svr.Proof.Quotation` | `Alaya.Evidence.Quotation` | Hole-free quotation, exact inverse and identity of validation actions |
| `Svr.Proof.Bounds` | `Alaya.Evidence.Bounds` | Strict reference ordering from compilation and relative completeness |

The SVR files re-export the same declarations. [Compatibility tests](../Svr/Migration.lean)
check definitional equality and the axiom footprint. The proof covers all
inference constructors by cases. The executable tests also check both
binder kinds and all 21 operations through concrete Rust source.
Successful compilation guarantees reconstruction of the proposal.
The independent validator still checks the fixed judgment and permissions.

`Svr.Proof.Surface`, the Rust reader and renderer, `Refine`, `Holes`,
`Splice`, `Specification`, the planner, mandatory obligation accounting
and publication remain downstream. Resource refinement and framing live
in [Replacing](../Svr/Proof/Replacing.lean).

The local cross-repository run at this pin rebuilt the Lean books and
passed Rust tests with both feature sets, extraction and Clippy. The
proof suite replayed 105 quoted obligations (800 steps) without search,
including STLC, and exercised the four presentations of the same child
of transitivity. It reported 118 expected rejections. M2 replayed the
four simplifier inputs through both paths and three compositions with
33 rejections. M3 preserved the client source, MIR and compiled theorem
across provider replacement. M4 recorded search counts of 0/0 and 2/7
for library/client after the private and public changes respectively,
with ten rejections including forced stale evidence.

SVR [887f96d](https://github.com/Wybxc/self-verified-rust/commit/887f96d6915a06e1ac2f20eca4c77aaaddb23d6a)
is the first downstream revision with these imports.

## Pure programs

[Alaya edbb3cb](https://github.com/Wybxc/Alaya/tree/edbb3cb15f62fef4e165b92a61caf6f144054ca4/Alaya/Program)
adds the optional `Alaya.Program` umbrella import.

| Earlier import | Alaya module under `Alaya.Program` | Meaning |
| --- | --- | --- |
| `Alaya.Examples.ProofLanguage` | `Plan`, `Block` | Indexed refinements and finite blocks |
| `Alaya.Examples.ProofExecution` | `Execution` | Symbolic outcomes, safety and weakest preconditions |
| `Svr.Contract` | `Contract` | Pure relation, normal-return refinement, total logical validity |
| `Svr.Proof.Program` | `Basic` | Derived statements and rules, with `Block` as the program type |
| `Svr.Proof.Sequence` | `Sequence` | Finite substitution and bind |
| `Svr.Proof.LogicalReturn` | `LogicalReturn` | Existence, return and the two runtime counterexamples |
| `Svr.Proof.Composition` | `Composition` | Binding at a declared postcondition, replacement, provider inlining |
| `Svr.Proof.Recursion` | `Recursion` | Well-founded calls with generalized arguments |

The earlier imports are compatibility entries. The declarations have
canonical names in Alaya. Clients using quotation of declaration names
should use those canonical names. `Svr.Script.Program` abbreviates
`Alaya.Program.Block`. The optional `Context` module proves replacement
at an indexed hole with all mandatory siblings preserved. That theorem
does not establish that a front end chose the correct task index.
The executable planner, permissions and dependency accounting are still
checked in SVR. The [runtime bridge](../Svr/Proof/Boundary.lean) and
[resource effect](../Svr/Proof/Effect.lean) require execution and spatial
evidence on top of the pure WP.

At this pin the old constructor, projection, WP and contract names
were checked against their new definitions. The full Lean build,
both Rust test configurations, extraction and Clippy passed. The same
105 proof round trips, 118 proof rejection probes, 33 M2 rejections,
the unchanged M3 client and all three M4 links passed again.

The downstream switch is [e8a9c10](https://github.com/Wybxc/self-verified-rust/commit/e8a9c102ef854891e34cf45a96fafdf2a1001fde).

## From a successful validator run

[Alaya 30d1332](https://github.com/Wybxc/Alaya/commit/30d1332ba31c85e3bc61c2553fbce84195babdca)
adds optional postconditions outside the checker. The import
`Alaya.Proof.Acceptance` provides `Session`, `Runs`, `Compiled`,
`Checked` and the projections from successful `validate` actions.
`validated_iff` characterizes the complete transition using the actual
authorized rule loader, compiler output, theorem declaration and kernel
check. `Alaya.Proof.Authorization` proves lookup preservation in both
table-building passes. `Alaya.Evidence.Acceptance` proves
`compiled_replay`, `validated_complete`, `validated_replay` and
`validated_facts`. The last theorem covers direct fact identifiers in
all submitted steps. It does not infer a transitive dependency policy.

[SVR acceptance](../Svr/Proof/Acceptance.lean) now specializes the
upstream facts to a fixed specification. Its additional premises are
declaration linking, absence of an implementation-specific termination
annotation and, for canonical text, representable names. The proof still
constructs a real plan, reconciles every obligation and relates review
to publication after validation. Publishing a theorem can fail for
reasons such as an occupied name. A successful kernel check in the
validator's disposable environment does not guarantee installation.
See [the precise completeness boundary](completeness.md).

The 370-job Lean build passed at this revision. The upstream
`validated_iff`, `validated_facts` and `validated_replay` theorems and the
downstream `complete` and `text_complete` theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`. A clean Alaya source
archive built the 62-job default target without loading the optional
layers and then compiled an external client using both layers.
The kernel files, Alaya root import and both upstream dependency
manifests are unchanged relative to `037cbd1`. Downstream checks again
passed all 105 round trips and the four-way replacement experiment,
with 118 proof, 33 M2 and ten link rejections. Both builds of the Rust
workspace passed 19 tests, and the provider swap retained the client.

The downstream acceptance change is
[26b54d3](https://github.com/Wybxc/self-verified-rust/commit/26b54d318d9e4c5e9e9b5897484248add2743ad4).

## Source compatibility

[Alaya 1eb9ce9](https://github.com/Wybxc/Alaya/commit/1eb9ce9211f9bad6df6eda297993ae0f94ab4801)
also exports the qualified recursors and case splitters for the old
`Alaya.Examples` imports. Merely exporting the type left
`Alaya.Examples.Block.rec` unresolved. The downstream compatibility
modules expose qualified constructors, projections and methods such as
`Svr.Evidence.Head.apply` and `Svr.Evidence.Ordered.inBounds`.
The old `Checked` projections specialize the upstream indices to
`Specification` and `Input`, so field notation works as before.

Rebuild clients from source after upgrading. There is no guarantee of
binary compatibility for compiled objects or exact namespace strings
obtained through reflection. The committed tests compare representative
qualified terms by definitional equality. A separate local check resolved
110 public spellings taken from the pre-migration source, including
the pure program definitions and evidence methods.

At the final pin an independent source tree without previous build
outputs fetched the five locked Lean dependencies, rebuilt all 370
Lean jobs and ran Rust formatting, Clippy, the two test configurations
and extraction. The 32 installed axiom reports matched the existing
workspace exactly. Both M2 paths and the composition checks agreed
apart from timing. The main workspace also passed the full proof,
provider replacement and public interface regressions at this pin.

## Conversion at the instruction boundary

After the first migration, [Alaya 13a6d09](https://github.com/Wybxc/Alaya/commit/13a6d096b114a46cffe5e29121b60380f19d7d0e)
added the optional `Alaya.Proof.Conversion` interface. Its
`AtStep.normal_faithful`, `beta_sound`, `convert_iff` and `convert_sound`
refer to actual successful instructions. The type comparison now uses
the existing structural equality decision procedure so that Lean can
inspect comparison under nested binders. The certificate operations and
protocol are unchanged. SVR first selected this revision in `14cd30f`.
[The variable case of substitution](signatures.md#a-shared-definition-before-induction)
uses this boundary for a visible change of notation.

[Alaya 4c7a698](https://github.com/Wybxc/Alaya/commit/4c7a698ca50be34022b8f1fc9caa821450517aad)
now supplies [instruction histories](https://github.com/Wybxc/Alaya/blob/4c7a698ca50be34022b8f1fc9caa821450517aad/Alaya/Proof/History.lean)
to both SVR package pins. The postcondition of a successful validation
includes every checked instruction, the prefix it saw and its original
scope. The proof of `compile_ordered` reuses that history. The protocol,
compiler and proof search code are unchanged. SVR owns the connection
from a review action to individual jobs and the interpretation of an
explicit beta row. The earlier milestones above record their own pins.

## Reproduction

Upstream runs `lake build`, `lake test`, `lake exe proofBench 0 100`,
Rust formatting, Clippy, workspace tests and the separate Lean request,
Rust solver and `alaya-check` commands in its CI. Downstream runs
[the full workflow](../.github/workflows/ci.yml). After both builds,
`python3 scripts/check_pins.py` checks the Lake declaration, manifest
and checkout along with Cargo metadata obtained using `--locked --offline`.
Run [`lake env lean scripts/CheckAxioms.lean`](../scripts/CheckAxioms.lean)
after the Lean build to list the transitive assumptions of installed
theorems from both packages. The command fails if it finds any other
axiom. Module-specific checks cover additional intermediate proofs.

A fixed SHA is required in both package managers. The check also rejects
local changes in the checked-out Alaya Lean sources and configuration.
Six in-memory negative probes independently vary the Lake declaration,
checkout and manifest, one Cargo dependency and the resolutions for
both Alaya Rust packages.
