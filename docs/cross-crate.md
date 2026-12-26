# Replaying proofs across a Cargo boundary

`svr-limits` supplies an ordinary i32 function. The independent
`svr-limit-client` calls it twice in [three](../crates/limit-client/src/consumer.rs).
The verification feature exports a mathematical API, Rust search strategy
and proof programs. The runtime crates need none of the proof dependencies
in their default feature set.

## Evidence path

1. [The producer](../crates/limits/src/verification.rs) registers a transparent
   predicate `limits.cap(a,b,z)` meaning `a ≤ z ∧ b ≤ z`. It lowers a
   [returning contract and a theorem](../crates/limits/src/laws.rs) and
   publishes a Rust strategy called `enclose`. Its search uses Alaya to
   unfold the predicate and prove both bounds. The strategy has no logical
   authority. Qualified names are stable across revisions.
2. [LimitExports](../LimitExports.lean) verifies the header and provider
   proof programs. The header carries no pointer to an arbitrary Lean
   theorem. The verifier checks typed signatures, interpretation, uniqueness,
   visibility, the supported revisions and exact agreement with the
   provider book. It installs the public rules by replay. The existence of
   an upper bound alone says nothing about a particular implementation.
3. The [client proof](../crates/limit-client/src/proofs.rs) has access to
   the header, registered logical basis and exported solver. Its independent
   checker imports the checked public module and the verifier. It checks
   the current header against the one embedded in the loaded artifact,
   then rechecks every public theorem against the current interpretation.
   There is no implementation in this import graph.
4. [Trace.generalize](../Svr/Link/Trace.lean) matches the two actual calls
   and the returned value. It derives a continuation universally quantified
   over **both** intermediate results subject only to the two postconditions.
   A second derivation reuses the checked obligations after comparing each
   sequent, permissions, strategy, location and local names. The kernel checks
   it at the type `Client.WP`, equivalent to two nested `Contract.call`s by
   `Client.wp_iff`. A proof that some suitable result exists would be
   insufficient to establish this property.
5. [LimitProvider](../LimitProvider.lean) independently checks the Rust
   implementation and its crate root. The comparison fragment has a
   two-ordering decision procedure proved complete for this grammar,
   including ties. [LimitLink.actual](../LimitLink.lean) applies
   `Client.link` to the checked provider and WP. For every triple of
   representable i32s, `LimitLink.three` shows that the word returned by the
   real call sequence is representable and at least each of the inputs.

The final source equalities cover the exact renderable Rust subset, including
the two crate roots. Compiler, Cargo feature resolution, the source semantics
of this subset and the host lowering of author proof syntax remain frontend
assumptions. A fresh replay starts from fixed Proof IR. Only a prefix of
monomorphic total calls followed by pure proof steps and a return of the last
binding is supported by this runtime trace pass. The general interface reader
works with Alaya signatures. This experiment pins a specific interpretation,
predicate, two contract revisions and theorem at the application boundary.
It does not implement arbitrary Rust ABI linking.

## Experiment

```sh
lake build
cargo test --workspace --locked --all-features
lake env python3 scripts/m4.py
```

[The test](../scripts/m4.py) edits a disposable Cargo workspace. It runs
actual Rust tests and builds each revision, extracts the public API, lowers
the client in a directory with only that API and its basis, and records
which solver calls really executed. It builds the verified modules outside
Lake's normal output tree. The client cannot import the experiment's provider
from its search path. On a private change the compiled exports and client
retain both their digest and modification time. Fresh processes still replay
all eight library and all eight client obligations, and recheck the provider
and the final link.

| Revision | New library searches | New client searches | Reused suggestions |
| --- | ---: | ---: | ---: |
| Cold build | 8 | 8 | 0 |
| Reverse the comparison and swap arms | 0 | 0 | 16 |
| Also require the result to equal an input | 2 | 7 | 7 |

[Exact names, strategies and rejections](../measurements/m4.json) are
compared on each run. The last change is strict. Returning 3 for (1,2)
satisfied the old contract and violates the new one. Only the two library
return obligations and seven client obligations in the changed local
context require new searches. The other client theorem still replays.
Runtime client, proof source and client Proof IR remain byte identical.
The [second version](../experiments/limits) stores the changed inputs and
evidence. The original [receipts](../proofs/limits) are checked by Lake.

[The cache](../crates/proof/src/cache.rs) indexes suggestions by obligation
name and compares the complete claim (including context, definitions and
permissions), directly permitted rule signatures and solver name. It is
untrusted. The test retains every current key but overwrites every suggestion
with its older counterpart, observes zero searches and checks the exact
stale bytes. Both replays must reject the wrong judgment. Other tests inject
an obsolete public module, different transparency, predicate body, logical
interpretation, a colliding ID, a lesser-value implementation and different
call arguments. Crashes and unrelated errors fail the experiment.

## Logical results and runtime operands

After measuring the three revisions, the runner builds one more Rust
client in the scratch checkout. It replaces `return top` with an explicit
existence proof and keeps the public law byte-for-byte identical. Using
only the public exports, [LogicalClient](../scripts/LogicalClient.lean)
checks the new program and evidence and proves
`∀ a b c, ∃ z, cap a b z ∧ cap b c z`. The runtime linker rejects those
same files. Its trace requires the actual returned operand, even when a
proof of existence happens to mention it. The generic rejection is also
proved in [Trace.logical_only](../Svr/Link/Trace.lean).
