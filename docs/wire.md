# Read and write raw expressions as JSON

For claims, rule catalogs, certificates and diagnostics, see the
[proof protocol](protocol.md).

The `alaya/1` format carries a raw expression and the number of available
type parameters. The receiving program chooses the signature and the
variable context. A document cannot add declarations, implementations or
proofs.

## Decode and check an expression

```lean
import Alaya.Protocol.Wire
import Alaya.Typing.Checker
import Alaya.Library.Arithmetic

open Alaya

def input := r#"["alaya/1",0,["lam",["con","Nat",[]],["var",0]]]"#

def inspectInput (text : String) : Except String RawTy := do
  let (n, raw) ← Wire.decode text
  let checked ← (check Arithmetic.lib.sig n [] raw).mapError Wire.diagnostic
  return checked.ty.erase

#guard (inspectInput input).toOption == some (.arr (.con "Nat") (.con "Nat"))
#guard Wire.encode 0 (.lam (.con "Nat") (.var 0)) == input
```

The example represents the identity function on natural numbers. Decoding
validates the JSON structure. Checking validates the identifiers, arities,
variable scope and application types. A document such as
`["alaya/1",0,["var",0]]` decodes successfully and fails in an empty
variable context.

## Format reference

Each document is a three-element array `["alaya/1", n, term]`. Indices and
`n` are nonnegative integers. IDs are strings. Arguments are arrays in
declaration order.

| Construct | Encoding |
| --- | --- |
| Type parameter | `["param", index]` |
| Type constructor | `["con", id, [type, …]]` |
| Propositions | `["prop"]` |
| Function type | `["arr", domain, codomain]` |
| Bound variable | `["var", index]` |
| Constant | `["const", id, [type, …]]` |
| Application | `["app", function, argument]` |
| Lambda | `["lam", domain, body]` |

The decoder accepts up to 512 nested term nodes and 256 nested type nodes.
The encoder produces compact JSON without a trailing newline. The
[example files](../AlayaTest/fixtures/) add a final newline for text tools.
See [the codec](../Alaya/Protocol/Wire.lean) for the exact diagnostics.
