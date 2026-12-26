# Alaya

Alaya is a Lean 4 library for building and checking logical expressions. Use it
when a tool needs to inspect a term as data, transform it under binders, and
prove what the result means in Lean.

The checker turns raw syntax into a term indexed by its scope and type. It also
proves that erasing the term recovers the exact input. You can supply your own
types, constants and interpretations, or start with the built-in library of
logic, arithmetic and lists.

## Try it locally

Install [Elan](https://lean-lang.org/install/). This repository pins Lean
4.34.1 and uses only the libraries shipped with Lean.

```sh
git clone https://github.com/Wybxc/Alaya.git
cd Alaya
lake build
lake test
```

## Check your first expression

Save this as `Try.lean` in the checkout and run `lake env lean Try.lean`.
The checks are silent on success.

```lean
import Alaya

open Alaya Alaya.Prelude

def increment : Raw := reify% (fun n : Nat => n + 1)

#guard (typeOf sig increment).toOption == some (.arr (.con "Nat") (.con "Nat"))

def checked := readTerm sig 0 [] increment (nat ⇒ᵀ nat)
example : checked.erase = increment := erase_readTerm _ _ _ _ _ rfl
example : closed I checked = (fun n : Nat => n + 1) := rfl

def generated : Nat → Nat := native% increment
example : generated 41 = 42 := rfl
```

`reify%` turns a Lean expression into raw syntax. `readTerm` requires a
successful check at the requested type. The two equations establish different
guarantees. The first identifies the input syntax. The second identifies the
function it denotes under the chosen interpretation `I`.

## Examples

- [Reflect a predicate and disprove an incorrect translation](Alaya/Examples/Arithmetic.lean)
- [Use a polymorphic theorem at two types](Alaya/Examples/Lists.lean)
- [Reuse a proof after combining libraries](Alaya/Examples/Modules.lean)
- [Register a tree type and its fold](Alaya/Examples/Tree.lean)

## License

Alaya is licensed under the [Apache License 2.0](LICENSE).
