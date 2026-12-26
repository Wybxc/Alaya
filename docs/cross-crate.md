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
assumptions. A fresh replay starts from fixed Proof IR.
The general interface reader
works with Alaya signatures. This experiment pins a specific interpretation,
predicate, two contract revisions and theorem at the application boundary.
It does not implement arbitrary Rust ABI linking.

## Reading a client from the public contract

[Six complete files](../corpus/three/README.md) compare the original
search experiment, three fully specified proofs, one local request for
automation and a logical result that cannot serve as a runtime trace.
In the [staged explicit program](../crates/limit-client/src/direct.rs)
each pair binds a result and the evidence provided by that call.

```rust
let (mid, (a_mid, b_mid)) = limits::maximum(a, b);
let (top, (mid_top, c_top)) = limits::maximum(mid, c);

let ab = limits::through(a_mid, b_mid, mid_top);
let b_top = Int::le_trans(b_mid, mid_top);
let bc = limits::through(b_top, c_top, Int::le_refl(top));
(top, (ab, bc))
```

The public theorem `through` moves two lower bounds through a common
intermediate value. The three proof arguments fix all four mathematical
arguments. On the last line that uses `through`, the intermediate value
is already `top`. The direct proof needs no unfolding of `cap`.

The optional `--api HEADER` on `svr-elab` uses the same untrusted
`Interface.import` as the proof-only Cargo binary. A direct application
of an imported returning law in a package pattern now retains its
identity, instantiation and explicit premise evidence in `Code.invoke`.
A binding of an ordinary existence proof still uses `Code.unpack`.
Neither operation by itself identifies a runtime result. For that,
the linker fixes the source trace and the contracts in the public API.

For an imported call, a site `#[using(...)]` must include the callee
itself even when there are no preconditions. The interface sets
`Input.external` independently of the proof. Later declarations cannot
extend that list. The [permissions lemmas](../Svr/Link/Permissions.lean)
establish this and prove that the planner and the independent interpreter
both enforce membership. The existing internal proof programs keep
their premise strategies. The [compiled client](../LimitClient.lean)
also checks the empty-mask failure at all three passes.

## Checking an interleaved proof

The continuation has to admit a proof between the two calls. Its
quantifiers introduce each result with its guarantee in source order.

```text
∀ a b c mid, guarantee a b mid →
  ∀ top, guarantee mid c top → cap a b top ∧ cap b c top
```

[Client.inOrder_iff](../Svr/Link/Client.lean) proves equivalence to the
original `Client.WP`. The first two projections see four variables,
the second two see five. Each projection has zero direct global rules.
A nested proof block uses ordinary pure planning inside its body and
returns to trace checking in its continuation through `bindLocalWith`.
Scope checks, mandatory cuts and evidence expressions are shared.
The runtime fragment accepts monomorphic calls with no preconditions,
pure evidence steps, lexical masks and local proof blocks. It requires
a final operand in the outer scope. It does not model arbitrary MIR.

* [Trace.matched](../Svr/Link/Trace.lean) proves that successful
  generalization entails exact equality of the projected callees,
  type instantiations, arguments and returned operand to the given trace.
  `local_trace` covers the outer projection of either kind of local proof.
  `no_fresh` proves the rejection of a non-runtime invocation that
  resolves to a new witness. These results concern the fixed Proof IR.
* `svr-link client-source API IR` prints canonical Rust evidence as a
  JSON string. `svr-link verify-closed API IR TEXT FILE ROOT` reads
  the decoded text, reconstructs every assignment from the module,
  then rechecks the text and the live API in a new process. The
  [module results](expressions.md#a-whole-explicit-file) apply at the
  `checkModule` boundary. There is no solver answer table on this path.
* `LimitLink.direct` depends on the explicit WP, the checked provider
  and the published `through`. A transitive dependency check excludes
  the old client WP and the existence theorem for `maximum`. The
  corresponding logical client does depend on that existence theorem.
  The [link](../LimitLink.lean) checks both alternatives at the same
  `Client.Correct` for the concrete program. The kernel checks the
  assembled certificates. We have no general correctness proof of the
  Rust reader, compilation to MIR or the complete trace planner.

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
all eight library obligations, the eight legacy client obligations and the
ten explicit client obligations, then recheck the provider and both links.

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
Runtime client, legacy proof source and legacy client Proof IR remain byte identical.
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

### Explicit client under revision

The search counts above apply to the unchanged legacy script. In
each revision the same Cargo experiment also builds the explicit
client binary, checks the current telescope of each theorem against
the legacy one and replays the proof with no solver on its path.
A private implementation change preserves the explicit client
source, IR and canonical text. Strengthening the guarantee changes
two tuple patterns in [direct.rs](../experiments/limits/direct.rs).
Each now skips the choice fact and projects the two inequalities
from the right of the postcondition. Neither the runtime client nor
the proof after these bindings changes.

| Input to the explicit client | `three` assignments | `upper_pair` assignments | Client searches |
| --- | ---: | ---: | ---: |
| Initial | 8 | 2 | 0 |
| Replacement implementation | 8 | 2 | 0 |
| Stronger public guarantee, adapted bindings | 8 | 2 | 0 |

The test injects earlier proof text into the current client. It
also tries the old client IR with evidence freshly printed for that
IR under the stronger API. A text equality check handles the first
case. In the second, the new first projection no longer proves the
old assertion. The checker has to validate the actual judgment.
These checks are additional to the original forced cache hits.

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
