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

## Reproduction

Upstream runs `lake build`, `lake test`, `lake exe proofBench 0 100`,
Rust formatting, Clippy, workspace tests and the separate Lean request,
Rust solver and `alaya-check` commands in its CI. Downstream runs
[the full workflow](../.github/workflows/ci.yml). After both builds,
`python3 scripts/check_pins.py` checks the Lake declaration, manifest
and checkout along with Cargo metadata obtained using `--locked --offline`.
A fixed SHA is required in both package managers.
