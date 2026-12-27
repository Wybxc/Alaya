# Checking a language change

Build the two independent executables once. The Python drivers use only the
standard library. Run from the checkout with the default Cargo target directory.

```sh
lake build alaya-proof
cargo build --locked -p alaya
lake env python3 scripts/controls.py
lake env python3 scripts/derivations.py
lake env python3 scripts/placement.py
lake env python3 scripts/language.py
```

| Change | First check | What a passing check establishes |
| --- | --- | --- |
| Lowering, scopes, permissions, holes | `controls.py` | Counterexamples reach the expected phase. A valid last line cannot hide a bad step. A solver cannot silently replace assigned evidence. |
| Source writer or independent reader | `derivations.py` | Six standalone derivations generate Rust modules. Cargo accepts them. The reader recovers the fixed claim, ordered allowlist and original certificate without search. |
| Congruence inference | `placement.py` | Rust agrees with exhaustive Lean enumeration on success, ambiguity and failure. The script compares assigned operands and actual hole targets. |
| Proof expressions and induction | `language.py` | Rust examples elaborate afresh and Lean installs their exact independently typed theorems. All ordinary proofs in this group are closed. |
| Definitions and goals | `cargo test --locked -p alaya --test math --test language` | Descriptors, syntax trees and module signatures resolve to the same logical terms. Abstract members still require actual definitions. |
| Lightweight API | `cargo check --locked -p alaya --no-default-features` | The library can be used without the module front end. |

Pull requests and pushes to main also run `lake build`, `lake test`,
`cargo test --workspace --locked`, formatting, Clippy and a request from
Lean answered by a Rust solver. To exercise implementation-specific
experiments, select **extended** when dispatching the workflow or run locally.

```sh
lake env python3 scripts/language.py --extended
lake exe proofBench 0 100
```

The extended suite checks replacement, placement under binders, captured
induction hypotheses, mixed solver and authored work, and agreement of
explicit and inferred arguments. It shares no theorem fixtures with the
default group. Run it when changing those mechanisms. Benchmarks and counts
of certificate nodes are measurements and have no pass threshold.

## Incremental Lean tests

Import each new Lean test in [AlayaTest.lean](../AlayaTest.lean). Running
`lake test` follows the same imports as a focused build. This lets the
wire examples depend on the wire fixtures and the saved theorem depend
on the proof fixture independently. A directory glob on the parent library
would build both under the parent's dependencies and miss input changes.

## Retiring tests

Keep one fast witness for each independent correctness property and a
counterexample for each trust boundary. Move a slow comparison out of
routine acceptance if an independent theorem already checks the same law.
Remove diagnostics tied to retired syntax, documentation excerpt matches,
fixed job counts and duplicate replays. Keep permission, scope, dependency
and exact certificate checks even when the final propositions agree.

The source books live in [tests/language](../tests/language). The runner
stages them together with Cargo and builds fresh IR in a temporary directory
for Lean. No test needs updates to committed generated files after a
whitespace-only source change. The independent statements and dependency
audits remain in the corresponding Lean files.
