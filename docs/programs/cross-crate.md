# Proving a Rust call across a crate boundary

Both packages keep proofs behind the Cargo feature `proofs`.

```sh
cargo alaya build -p limits --lib -F proofs
cargo alaya -p limit-client --example direct -F proofs --no-search
cargo alaya -p limits -p limit-client --all-targets -F proofs
```

The first command publishes a [replayable archive](../modules.md) with
the provider's predicate and public laws. The second checks just the explicit
client and replays that archive. The third checks the current provider and
both clients in one invocation. Each client sees just the public signatures.
Use `cargo alaya verify links` for the execution theorems, isolated builds,
interface mutations and replay of stale inputs.

The [library](../../examples/limits/src/verification.rs) declares `cap(a, b, top)`
using Alaya's `#[logic]`. It means that both inputs are at most `top`.
[The proof module](../../examples/limits/src/laws.rs) imports it with
`#[alaya::module(definitions(cap))]`. The Rust exporter and the driver
derive the header from that same list. The module establishes two laws.

* `maximum` packages a common upper bound.
* `through` turns two bounds at `mid` and a proof of `mid <= top` into
  `cap(a, b, top)`. Its last step requests the Rust strategy `enclose`.

The header exports a single list of logical laws. Only SVR designates
`maximum` as the contract of a runtime call, after comparing the header
with the supported source-level API. The verifier fixes the interpretation
of the predicate and checks the
evidence for both laws. It exports only the [public interface](../../validation/proofs/limits/public/api.json)
and the checked public declarations to the client. The
[provider](../../validation/proofs/limits/LimitProvider.lean) must separately establish that the Rust
implementation fulfills the contract.

## Two ways to supply the same evidence

[The closed client](../../examples/limit-client/src/direct.rs) opens both
packages and names the proof for each input. The first result is `mid`.
The second result is `top`. It uses transitivity to carry `b <= mid`
through the second call, then applies `through` for the last two bounds.
[The other client](../../examples/limit-client/src/proofs.rs) asks a solver for
specific steps via `auto()`. Both have the same public propositions.

[The client checker](../../validation/proofs/limits/LimitClient.lean) also compares the sequence of
calls, actual arguments and final return with the
[consumer](../../examples/limit-client/src/consumer.rs). It cannot infer which
value the program returned from an existence proof. The
[logical control](../../validation/tests/LogicalClient.lean) validates an existential
result whose execution link must fail. [The link](../../validation/proofs/limits/LimitLink.lean)
combines each checked client with the matched provider and audits the
dependencies of the resulting proofs.

## Replacement experiment

Run `cargo alaya verify links`. [The driver](../../validation/scripts/links.py) stages
three builds in `validation/out/cross`. It gets each client module from
`cargo alaya inspect` on the selected library and explicit example.
The [consumer tool](../../validation/tools/limit-tools/src/bin/limits-client.rs)
reads that module and the public header as data. The report
in `validation/out/cross/report.json` lists
the searched and reused obligations and the reasons for rejection. An
observed run with the proof-value API gave the following search counts.

| Change | Library | Client | Invariant |
| --- | ---: | ---: | --- |
| Empty cache | 3 | 7 | Only holes go to a solver |
| Private implementation | 0 | 0 | Public and client artifacts remain fixed |
| Stronger public result | 2 | 6 | Only `maximum` and `three` require fresh search |

The cache tests require the right dependencies to change. They do not
freeze the number of steps in a proof. The stronger public result includes
a choice between the inputs. The [explicit client](../../validation/experiments/limits/direct.rs)
must unpack the extra evidence. The client with holes keeps its source.
Assigned steps remain fixed even when the cache is empty.

A forced cache hit replaces proposals under current keys with old evidence.
Independent review must reject stale exports, client suggestions, direct
evidence and compiled headers. Further controls change transparency,
predicate body, interpretation, exported IDs, call operands and the Rust
comparison. Verifier processes receive an isolated import path. The native
compilation steps have no solver on their executable search path.
