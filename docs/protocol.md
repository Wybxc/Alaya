# Proof interchange format

Use this reference when implementing a producer or storing a proof for
later [independent checking](proofs.md). The verifier supplies the library
and claim. The producer supplies the certificate. Files are UTF-8 JSON.
Every listed field is required. Send unique keys, no extra fields and
the exact version strings. Indices, arities and budgets are nonnegative
integers. IDs are strings.

Types and terms use the recursive [term encodings](wire.md#format-reference)
directly, without an `alaya/1` wrapper. All lists use JSON arrays.
Examples use `P → P` with a local proposition `P`.

## Claim

```json
{
  "format": "alaya/claim/1",
  "name": "identity",
  "definitions": [],
  "allowed": [],
  "params": 0,
  "vars": [["prop"]],
  "hypotheses": [],
  "target": ["app", ["app", ["const", "Imp", []], ["var", 0]], ["var", 0]]
}
```

| Field | Meaning |
| --- | --- |
| `name` | Label echoed on success. Proof identity depends on the statement and its interpretation. |
| `definitions` | Named functions in dependency order. Each may use earlier declarations. |
| `allowed` | Distinct rule IDs selected from the verifier's catalog. Every `fact` step is subject to this list. |
| `params` | Number of universally quantified type parameters. They are numbered in declaration order. |
| `vars` | Types of the free term variables, newest first. |
| `hypotheses` | Propositions in that variable context, newest first. |
| `target` | The proposition to prove in this context. |

A definition has fields `id`, `params`, `args`, `result`, `body` and
`transparency`. `id` must be fresh. Its type parameter count is local to
the definition. Argument types are in declaration order. In the body,
variable 0 denotes the **last** argument. The body has the given result
type and no access to the claim's local variables. Transparency is
`"transparent"` or `"opaque"`. An explicit `unfold` instruction can name
either, consistent with [explicit expansion](functions.md).

## Certificate

```json
{
  "format": "alaya/certificate/1",
  "scopes": [[0, "assume", ["var", 0]]],
  "steps": [[1, ["hyp", 0]], [0, ["intro", 0]]],
  "conclusion": 1
}
```

- Scope 0 is the claim's context and has no entry in `scopes`. Entry
  number `i`, counted from zero, creates scope `i+1`. Each parent must
  already exist. A child extends the parent by one binder.
- `[parent,"var",type]` pushes a variable at index zero and shifts free
  variable references in inherited hypotheses. `[parent,"assume",term]`
  pushes a hypothesis at index zero without changing variable indices.
- A step is `[scope,instruction]`. Its ID is its zero-based array index.
  Step references must point backward. Sharing is allowed. Premises must
  be in the same scope unless the instruction explicitly crosses a boundary.
- `conclusion` designates a step in scope 0 with exactly the requested
  target. It need not be the last step. Every step is processed, even if
  unreachable from this one. The kernel checks the resulting root proof.

### Instructions

In the following table `i` and `j` are earlier step IDs, `p` and `q` are
proposition terms, `x` is a term and `k` is a reduction budget.
The checker computes each step's statement from its operands.

| Instruction | Result or requirement |
| --- | --- |
| `["fact",id,types]` | Instantiate an authorized rule with its full list of type arguments. |
| `["hyp",index]` | Use a hypothesis in the current scope. |
| `["weaken",i]` | Import a result from the immediate parent, shifting variables if needed. |
| `["intro",i]` | Discharge a direct child. A variable yields universal quantification, an assumption yields implication. |
| `["specialize",i,args]` | Apply consecutive universal quantifiers to typed arguments. |
| `["apply",i,j]` | From `p → q` and `p`, obtain `q`. |
| `["pair",i,j]` | Conjoin two statements. |
| `["first",i]`, `["second",i]` | Project a conjunct. |
| `["witness",p,x,i]` | Establish existential `p` using a proof of its predicate at `x`. |
| `["casesExists",i,j,q]` | For `i : ∃ x, P x` and `j : ∀ x, P x → q`, obtain `q`. The fresh variable cannot occur free in the result. |
| `["refl",x]` | Prove `x = x`. |
| `["symm",i]`, `["trans",i,j]` | Reverse an equality or join equalities with matching endpoints. |
| `["congr",i,j]` | From `f = g` and `x = y`, obtain `f x = g y`. |
| `["funext",i]` | Abstract a direct variable child proving pointwise equality. |
| `["rewrite",i,dir,path,before,after]` | Prove `before = after` using one equality at the specified location. |
| `["transport",i,j]` | From `p = q` and `q`, obtain `p`. |
| `["convert",p,i,k]` | Obtain `p` when it and the premise have identical β-normal forms within budget `k` each. |
| `["beta",i,k]` | Return the β-normal form of the premise within budget. |
| `["unfold",id,p,i]` | Establish `p` when the premise equals its named head expansion after β-normalization, with a budget of 4096. |

In `rewrite`, `dir` is `"forward"` or `"backward"`. Each element of
`path` is `"fn"` or `"arg"` and selects one side of an application, from
the root down. An empty path selects the entire term. The checker
reconstructs the replacement and compares it with `after`. For a lambda
body, use a variable scope followed by `funext`. See the
[Lean rules](../Alaya/Proof/Kernel/Rules.lean) and
[Rust representation](../crates/alaya-core/src/proof.rs).

## Catalog and response

`alaya-check catalog` emits `format: "alaya/catalog/1"` and three arrays.

| Array | Fields of each object |
| --- | --- |
| `types` | `id`, `arity` |
| `constants` | `id`, `params`, `type` |
| `rules` | `id`, `params`, `statement` |

The checker never loads Lean declarations or native bindings from this
JSON. The catalog version identifies the encoding. Record the verifier's
library and revision separately.

Success carries `ok: true`, the claim `name`, the number of `steps`, the
`conclusion` index and sorted `dependencies`. These are the distinct
catalog IDs reached by following proof edges from the conclusion. They
exclude unreachable nodes and do not expand library proofs.

Failure carries `ok: false`, `phase`, `message`, `step` and `scope`.
An unavailable location is `null`. The [codec](../Alaya/Protocol/Proof.lean)
rejects unexpected fields, versions, array lengths and instruction tags.
This format defines no resource quota for an entire request. Applications
handling large inputs should also bound file size and checking time.
