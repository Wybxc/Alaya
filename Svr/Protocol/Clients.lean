import Svr.Protocol.Input

/-! Client manifests, replay keys and candidate transport. Which clients
can reuse proof terms is decided by the verifier. -/
namespace Svr.Protocol
open Lean

def signature (f : Input.Procedure) (slots : List Json) (libs : List (String × Json)) : Json :=
  let used := f.libraries ++ slots.flatMap fun j =>
    ((Input.slot j).toOption.map Input.Slot.libraries).getD []
  let refs := libs.filter fun entry => used.contains entry.1
  Json.mkObj [("format", .str Input.programFormat), ("contract", f.contract), ("using", f.applications),
    ("libraries", toJson refs), ("slots", toJson slots)]

structure ManifestEntry where
  label : String
  inputs : Json
  result : Input.Slot

def manifestEntry (label : String) (inputs result : Json) : Json :=
  .arr #[.str label, inputs, result]

def decodeManifest (contents : String) : Except String (List ManifestEntry) := do
  let .ok (.arr entries) := Json.parse contents | throw "invalid client manifest"
  let mut records := []
  for entry in entries do
    let .arr #[.str label, inputs, output] := entry | throw "invalid client entry"
    let .ok api := Input.slot output | throw "invalid client API"
    records := ManifestEntry.mk label inputs api :: records
  if records.isEmpty || !(records.map ManifestEntry.label).Nodup then throw "invalid client list"
  return records

def clientHint (data : Json) (f : Input.Procedure) (slots : List Json)
    (libraries : List (String × Json)) : Json × Json :=
  let key := Json.mkObj [("source", f.source), ("signature", signature f slots libraries)]
  let entry := data.getObjValD f.label
  (key, if entry.getObjValD "key" == key then entry.getObjValD "proof" else .null)

def candidate (key proof : Json) : Json :=
  Json.mkObj [("key",key), ("proof",proof)]

def readCandidates (path : String) : IO Json := do
  try
    return (Json.parse (← IO.FS.readFile path)).toOption.getD .null
  catch _ => return Json.null

end Svr.Protocol
