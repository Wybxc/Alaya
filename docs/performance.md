# Estimate replay cost

There are two different questions. How does the [scoped proof checker](proofs.md)
scale on a large certificate? And when would a specialized reflected checker
help? The workloads below have different goals, so compare strategies only
within a workload.

## Reproduce the measurements

```sh
lake -d benchmarks build proofBench
lake -d experiments/proof-strategies build alaya-check
lake -d benchmarks env benchmarks/.lake/build/bin/proofBench 5 10000 > timings.csv
lake -d benchmarks exe proofBench export /tmp/alaya-large
lake -d experiments/proof-strategies exe alaya-check /tmp/alaya-large/rewrites.claim.json /tmp/alaya-large/rewrites.proof.json
```

The first number sets the number of measured trials, the second the maximum
size. Trial zero warms the process. All timings below are medians of five
subsequent trials on one arm64 macOS machine running Lean 4.34.1. The CSV
uses microseconds. The tables use milliseconds. Timings exclude imports,
input construction, search, disk I/O and process startup. Each kernel check
adds a new theorem to a disposable copy of the same initial environment.
The benchmark fails if any check fails.

## The full checker

[Workloads](../benchmarks/Bench/Workloads.lean) builds a certificate and a separate
claim. [The driver](../benchmarks/Bench/Proofs.lean) parses the certificate JSON,
prepares a candidate declaration, then checks it against `Claim.holds`.
The claim is already in memory. The byte count covers compact certificate
JSON. Total is the median of per-run sums.

| Workload | Size | Nodes | Bytes | Decode | Prepare | Kernel | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| binders | 8 | 9 | 435 | 0.02 | 0.16 | 33.14 | 33.30 |
| binders | 32 | 33 | 1536 | 0.03 | 0.42 | 63.25 | 63.70 |
| binders | 64 | 65 | 3008 | 0.05 | 1.22 | 100.91 | 102.17 |
| binders | 128 | 129 | 6039 | 0.08 | 4.38 | 181.82 | 186.27 |
| polymorphic | 100 | 298 | 8872 | 0.10 | 1.42 | 61.65 | 63.17 |
| polymorphic | 1000 | 2998 | 91420 | 0.94 | 12.78 | 59.38 | 72.68 |
| polymorphic | 10000 | 29998 | 943918 | 9.27 | 130.38 | 84.16 | 223.27 |
| registry | 100 | 1 | 98 | 0.01 | 0.17 | 10.21 | 10.39 |
| registry | 1000 | 1 | 98 | 0.01 | 0.56 | 10.44 | 10.98 |
| registry | 10000 | 1 | 98 | 0.01 | 5.07 | 10.12 | 15.18 |
| rewrites | 100 | 201 | 20557 | 0.21 | 0.59 | 56.18 | 56.96 |
| rewrites | 1000 | 2001 | 206508 | 2.02 | 4.60 | 65.18 | 71.80 |
| rewrites | 10000 | 20001 | 2084009 | 19.95 | 47.42 | 72.28 | 139.78 |
| sharing | 100 | 102 | 2024 | 0.04 | 0.33 | 47.77 | 48.18 |
| sharing | 1000 | 1002 | 20026 | 0.28 | 1.83 | 46.33 | 48.39 |
| sharing | 10000 | 10002 | 209028 | 2.66 | 16.35 | 55.26 | 74.33 |

- **rewrites** alternates forward and reverse applications of `Nat.zero_add`
  under `Nat.succ`. The conclusion stays small. One specialization is shared.
  The identical contexts favor kernel sharing. This does not measure 10,000
  distinct growing terms.
- **sharing** uses one equality and its symmetric form at all leaves of a
  balanced transitivity tree. Size counts uses, including repeated references.
- **polymorphic** alternates `List.nil_append` at natural numbers and booleans.
  Conjunction and projection combine the results. Every node is reachable.
- **binders** quantifies over the indicated number of naturals. The innermost
  proof refers to the outermost variable. Even a small certificate can spend
  substantial time reducing the interpretation of its target.
- **registry** adds unrelated constants to the verifier's library and then
  proves `True`. Preparation includes indexing those entries. For adding
  checked definitions, see [registration measurements](incremental.md#measure-the-cost).

The export command also writes `sharing`, `polymorphic` and `binders` pairs.
These exercise exactly the CLI used for client proposals.

## When is reflection useful?

[The experiment](../benchmarks/Bench/Reflection.lean) uses a restricted language of
independent rewrites between `0 + (x + i)` and `x + i` for distinct offsets
`i`. A balanced conjunction requires every result. Each strategy proves the
same proposition within each row. The reflected checker verifies the proposed
direction and endpoints. Its soundness theorem is proved by induction.

- **Reflected** invokes the theorem once and uses kernel conversion to check the entire batch.
- **Generated** produces a Lean equality proof at each leaf and a conjunction proof at each join.
- **Hybrid** reflects subtrees of at most 32 rewrites and generates the remaining joins.

The table includes proof assembly and kernel checking. Each strategy receives
the same prepared input, including both forms of the target. The interpreted
goal calls `Batch.goal` on encoded data. The native goal is an explicit
conjunction of Lean equalities. Moving between them has a conversion cost.

| Goal representation | Rewrites | Reflected | Generated | Hybrid |
| --- | ---: | ---: | ---: | ---: |
| Interpreted | 100 | 1.96 | 6.58 | 2.00 |
| Native | 100 | 4.49 | 0.91 | 4.68 |
| Interpreted | 1,000 | 19.92 | 81.04 | 24.40 |
| Native | 1,000 | 49.84 | 9.69 | 52.31 |
| Interpreted | 10,000 | 299.41 | 1041.51 | 341.02 |
| Native | 10,000 | 771.77 | 144.51 | 711.89 |

The fastest strategy changes with the target representation. The reflected
proof already returns the interpreted proposition. A generated proof fits the
explicit native statement directly. This example gives no consistent advantage
to a fixed chunk size. It is a reason to measure both the encoding and the
final conversion before specializing a checker. The standalone checker still
generates ordinary proof terms for general DAGs.
