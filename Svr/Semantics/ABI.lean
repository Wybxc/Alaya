import Svr.Semantics.Run

/-! An external caller may supply a flat sequence of bytes in the normalized
layout. The same CFG runner executes the call after input decoding. -/
namespace Svr.Semantics
open Svr.Rust

def encodeABI (types : List ScalarType) (s : Values) : Radium.Value :=
  (packFields types (snapshot s 0 types.length)).map Radium.Cell.byte

def decodeABI (types : List ScalarType) (v : Radium.Value) : Option (List Int) :=
  unpackFields types (Radium.bytes v)

private theorem packed_bytes (types : List ScalarType) (xs : List Int) :
    Radium.bytes ((packFields types xs).map Radium.Cell.byte) = packFields types xs := by
  induction types generalizing xs with
  | nil => rfl
  | cons ty types ih =>
    cases xs with
    | nil => rfl
    | cons v xs =>
      rw [packFields, List.map_append, Radium.bytes_append, ih]
      simp [Radium.bytes, Function.comp_def]

theorem decode_encodeABI {types : List ScalarType} {s : Values}
    (native : Representable types) (ok : fits s 0 types) :
    decodeABI types (encodeABI types s) = some (snapshot s 0 types.length) := by
  rw [decodeABI, encodeABI, packed_bytes, unpack_snapshot native ok]

inductive ByteResult where
  | timeout
  | fault
  | returned (output : Radium.Value)
  deriving DecidableEq, Repr

def Image.runBytes (image : Image) (fuel : Nat) (input : Radium.Value) : ByteResult :=
  let layout := image.body.cfg.signature
  match decodeABI layout.inputs input with
  | none => .fault
  | some args =>
    match image.run fuel (ofFields args) with
    | .timeout => .timeout
    | .fault => .fault
    | .returned r => .returned (encodeABI layout.outputs r)

theorem Image.invalid_input {image : Image} {v : Radium.Value}
    (bad : decodeABI image.body.cfg.signature.inputs v = none) (fuel : Nat) :
    image.runBytes fuel v = .fault := by simp [runBytes, bad]

end Svr.Semantics
