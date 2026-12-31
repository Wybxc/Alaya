import Svr.Spec.Annotation
import Svr.Spec.Facts
import Svr.Protocol.Certificate
import Svr.Spec.Predicate

/-! Decode the closed wire syntax. This stage neither explores the CFG nor
infers contracts, selects implementations or constructs Lean terms. -/
namespace Svr.Protocol
open Svr.Rust
open Alaya
open Svr.Spec
open Lean Lean.Elab Alaya.Language.Codec

namespace Input

def programFormat := "svr/program/28"

private def number (j : Json) : Except String Int := do
  let some n := (← j.getStr?).toInt? | throw "expected decimal integer"
  return n

private def integer : String → Except String Integer
  | "u8" => .ok .u8
  | "u16" => .ok .u16
  | "u32" => .ok .u32
  | "u64" => .ok .u64
  | "u128" => .ok .u128
  | "usize" => .ok .usize
  | "i8" => .ok .i8
  | "i16" => .ok .i16
  | "i32" => .ok .i32
  | "i64" => .ok .i64
  | "i128" => .ok .i128
  | "isize" => .ok .isize
  | _ => .error "invalid Rust integer type"

private def rustType : Nat → Json → Except String RustType
  | 0, _ => throw "Rust type too deep"
  | fuel+1, j => do
    fields j ["layout","kind"]
    let info ← j.getObjVal? "layout"
    fields info ["size","align"]
    let l : Svr.Rust.Layout := ⟨← (← info.getObjVal? "size").getNat?, ← (← info.getObjVal? "align").getNat?⟩
    let field := fun (f : Json) => do
      fields f ["offset","ty"]
      return (← (← f.getObjVal? "offset").getNat?, ← rustType fuel (← f.getObjVal? "ty"))
    let ty : RustType ← match ← arr (← j.getObjVal? "kind") with
      | [.str "int", .str name] => pure (.int l (← integer name))
      | [.str "atomic", .str name] => pure (.atomic l (← integer name))
      | [.str "bool"] => pure (.bool l)
      | [.str "never"] => pure (.never l)
      | [.str "operation"] => pure (.operation l)
      | [.str "slice", el, .bool shared] => do
        let .int element k ← rustType fuel el | throw "expected an integer slice element"
        pure (.slice l element k shared)
      | [.str "addr", .bool wr, el] => do
        let t ← rustType fuel el
        match t with
        | .int .. | .bool .. =>
          let some ty := t.scalar? | throw "expected a scalar element"
          pure (.dataPtr l wr ty)
        | _ => throw "expected an integer or boolean pointer element"
      | [.str "element_loan",root,element,.bool opt] => do
        let ty ← rustType fuel element
        unless ty matches .int .. | .bool .. do throw "invalid loan element"
        let some el := ty.scalar? | throw "invalid loan element"
        pure (.elementLoan l (← rustType fuel root) el opt)
      | [.str "projected",.str owner,.str value,.bool opt] => pure (.projected l owner value opt)
      | [.str "box",.str path,.bool nullable,inner] => do
        let payload ← match inner with
          | .null => pure none
          | j => do
            let t ← rustType fuel j
            match t with
            | .int .. | .bool .. => pure t.scalar?
            | _ => throw "expected a scalar box payload"
        pure (.boxed l path nullable payload)
      | [.str "enum",.str path,n,.bool s] => pure (.enumeration l path (← n.getNat?) s)
      | [.str "array",elem,layout] => do
        let el ← rustType fuel elem
        let name ← match el with
          | .int _ kind => pure (reprStr kind)
          | .bool .. => pure "bool"
          | _ => throw "expected an integer or boolean array element"
        let offsets ← many Json.getNat? layout
        -- A fixed array has the ordinary product ownership rules. Its
        -- length and stride are determined independently of projections.
        let stride := el.layout.size
        unless l.align == el.layout.align && l.size == stride * offsets.length &&
            offsets == (List.range offsets.length).map (· * stride) do
          throw "invalid array element layout"
        pure (.product l (some s!"[{name}; {offsets.length}]") (offsets.map (·,el)))
      | [.str "tuple",fs] => pure (.product l none (← many field fs))
      | [.str "struct",.str path,fs,.bool d] => pure (.product l (some path) (← many field fs) d)
      | [.str "mut",t] => pure (.pointer l .exclusive (← rustType fuel t))
      | [.str "shared",t] => pure (.pointer l .shared (← rustType fuel t))
      | [.str "raw",t] => pure (.pointer l .raw (← rustType fuel t))
      | _ => throw "invalid Rust type"
    unless ty.valid do throw "invalid Rust layout"
    return ty

private def abi (j : Json) : Except String Svr.Rust.Signature := do
  fields j ["parameters","result","may_unwind"]
  let s : Svr.Rust.Signature :=
    ⟨← many (rustType 128) (← j.getObjVal? "parameters"), ← rustType 128 (← j.getObjVal? "result"),
     ← (← j.getObjVal? "may_unwind").getBool?⟩
  unless s.observable do throw "unsupported type in scalar observation"
  return s

private def testOp : String → Except String TestOp
  | "add" | "sub" | "mul" => .error "arithmetic requires a machine instruction"
  | "eq" => .ok .eq
  | "ne" => .ok .ne
  | "lt" => .ok .lt
  | "le" => .ok .le
  | "and" => .ok .and
  | "or" => .ok .or
  | key => .error s!"unknown scalar operation {key}"

private def op : String → Except String Op
  | "same_address" => .ok .sameAddress
  | "add" => .ok .add
  | "sub" => .ok .sub
  | "mul" => .ok .mul
  | key => TestOp.toOp <$> testOp key

private def expression (limit : Nat) : Nat → Json → Except String Scalar
  | 0, _ => throw "expression too deep"
  | fuel+1, j => do
    match ← arr j with
    | [.str "int", n] => return .num (← number n)
    | [.str "slot", k] =>
      let i ← k.getNat?
      unless i < limit do throw s!"invalid operand {i}"
      return .slot i
    | [.str key, a, b] =>
      return .bin (← op key) (← expression limit fuel a) (← expression limit fuel b)
    | _ => throw "invalid scalar expression"

private def formula {P V : Type} (addr : V → Except String P)
    (term : Json → Except String V) : Nat → Json → Except String (Svr.Spec.Formula P V)
  | 0, _ => throw "spatial assertion too deep"
  | fuel+1, j => do
    let sub := formula addr term fuel
    match ← arr j with
    | [.str "emp"] => return .emp
    | [.str "pure", p] => return .pure (← term p)
    | [.str "own", x] => return .own (← addr (← term x))
    | [.str "exists_at", x, p] => return .existsAt (← addr (← term x)) (← sub p)
    | [.str "points_to", x, v] => return .pointsTo (← addr (← term x)) (← term v)
    | [.str "sep", a, b] => return .sep (← sub a) (← sub b)
    | [.str "either", a, b] => return .either (← sub a) (← sub b)
    | _ => throw "invalid spatial assertion"

private def slotOf : Scalar → Except String Nat
  | .slot i => .ok i
  | _ => throw "a contract resource must name a borrowed field"

/-- Only clauses may contain ghost calls. Theorem arguments use scalar
expressions. Executable operands have a separate decoder for places. -/
private def clause (limit : Nat) : Nat → Json → Except String Clause
  | 0, _ => throw "contract clause too deep"
  | fuel+1, j => do
    let sub := clause limit fuel
    match ← arr j with
    | [.str "spatial", p] => return .spatial (← formula slotOf (expression limit fuel) fuel p)
    | [.str "predicate", defs, args] =>
      let ds ← many Proof.Protocol.decodeDefinition defs
      let some d := ds.getLast? | throw "empty predicate"
      return .predicate ⟨ds.dropLast, d⟩ (← many (expression limit fuel) args)
    | [.str "not", p] => return .neg (← sub p)
    | [.str "and", p, q] => return .both (← sub p) (← sub q)
    | [.str "or", p, q] => return .either (← sub p) (← sub q)
    | [.str "iff", p, q] => return .equiv (← sub p) (← sub q)
    | _ => return .scalar (← expression limit (fuel+1) j)

private def point (j : Json) : Except String Point := do
  let [b,i] ← arr j | throw "invalid MIR point"
  return ⟨← b.getNat?, ← i.getNat?⟩

private def projection (j : Json) : Except String Svr.Rust.Projection := do
  if j == .str "deref" then return .deref
  fields j ["field"]
  return .field (← (← j.getObjVal? "field").getNat?)

private def place (j : Json) : Except String Place := do
  fields j ["local","projection"]
  return ⟨← (← j.getObjVal? "local").getNat?, ← many projection (← j.getObjVal? "projection")⟩

private def placed {α P : Type} (parseOp : String → Except String α)
    (copy : Place → P) (take : Option (Place → P)) :
    Nat → Json → Except String (PlaceExpr α P)
  | 0, _ => throw "operand too deep"
  | fuel+1, j => do
    match ← arr j with
    | [.str "int", n] => return .num (← number n)
    | [.str "read", p] => return .read (copy (← place p))
    | [.str "move", p] =>
      let some move := take | throw "proof observations cannot move a place"
      return .read (move (← place p))
    | [.str key, a, b] => return .bin (← parseOp key) (← placed parseOp copy take fuel a) (← placed parseOp copy take fuel b)
    | _ => throw "invalid MIR operand"

private def operand (j : Json) : Except String Operand := do
  if let [.str "unit"] ← arr j then return .unit
  placed testOp OperandPlace.copy (some OperandPlace.move) 128 j
private def proofTerm : Json → Except String ProofTerm := placed op id none 128

private def argument (j : Json) : Except String Argument := do
  if let [.str "mut", h] ← arr j then return .loan (← h.getNat?) false
  if let [.str "shared", h] ← arr j then return .loan (← h.getNat?) true
  return .value (← operand j)

private def destination (j : Json) : Except String Destination := do
  if let .ok [.str "ref", h] := arr j then return .reference (← h.getNat?)
  if let .ok [.str "outcome",dst,f,d,c] := arr j then
    return .outcome (← place dst) (← f.getNat?) (← d.getNat?) (← c.getNat?)
  return .value (← place j)

private def indexBase (j : Json) : Except String IndexBase := do
  match ← arr j with
  | [.str "slice", h] => return .slice (← h.getNat?)
  | [.str "element", h] => return .element (← h.getNat?)
  | [.str "buffer", p] => return .buffer (← place p)
  | _ => throw "invalid indexed storage"

private def memberField (j : Json) : Except String (Nat × RustType) := do
  fields j ["offset","ty"]
  return (← (← j.getObjVal? "offset").getNat?, ← rustType 64 (← j.getObjVal? "ty"))

private def statement (j : Json) : Except String Statement := do
  match ← arr j with
  | [.str "live", p] => return .live (← p.getNat?)
  | [.str "dead", p] => return .dead (← p.getNat?)
  | [.str "nop"] => return .nop
  | [.str "marker"] => return .marker
  | [.str "is_null",dst,src] => return .isNull (← place dst) (← place src)
  | [.str "cast_pointer",dst,src] => return .castPointer (← place dst) (← place src)
  | [.str "assign", dst, values] => return .assign (← place dst) (← many operand values)
  | [.str "is_some",dst,src] => return .isSome (← place dst) (← place src)
  | [.str "read_member",dst,owner,f] =>
    let (off,ty) ← memberField f
    return .readMember (← place dst) (← place owner) off ty
  | [.str "store_member",owner,f,v] =>
    let (off,ty) ← memberField f
    return .storeMember (← place owner) off ty (← operand v)
  | [.str "slice_len", dst, h] => return .sliceLen (← place dst) (← h.getNat?)
  | [.str "load_index", dst, h, i] => return .loadIndex (← place dst) (← indexBase h) (← operand i)
  | [.str "store_index", h, i, v] => return .storeIndex (← indexBase h) (← operand i) (← operand v)
  | [.str "arithmetic", dst, .str key, lhs, rhs, .bool flag] =>
    let op : Arithmetic ← match key with
      | "add" => pure .add
      | "sub" => pure .sub
      | "mul" => pure .mul
      | _ => throw "invalid arithmetic operation"
    return .arithmetic (← place dst) op (← operand lhs) (← operand rhs) flag
  | [.str "borrow", dst, src] => return .borrow (← dst.getNat?) (← place src)
  | [.str "lend_index", dst, owner, base, i] =>
    return .lendIndex (← dst.getNat?) (← owner.getNat?) (← indexBase base) (← operand i)
  | [.str "borrow_prefix", dst, src] => return .borrowPrefix (← dst.getNat?) (← src.getNat?)
  | [.str "pack", src] => return .pack (← src.getNat?)
  | [.str "unpack", src, dst] => return .unpack (← src.getNat?) (← dst.getNat?)
  | [.str "raw", dst, src] => return .raw (← dst.getNat?) (← place src)
  | [.str "recover", src, dst] => return .recover (← src.getNat?) (← dst.getNat?)
  | [.str "transfer", src, dst] => return .transfer (← src.getNat?) (← dst.getNat?)
  | _ => throw "invalid MIR statement"

private def alternative (j : Json) : Except String (Int × Nat) := do
  let [test, target] ← arr j | throw "invalid switch case"
  let [.str "int", n] ← arr test | throw "expected a constant switch key"
  return (← number n, ← target.getNat?)

private def bufferElement (f : Json) : Except String ScalarType := do
  let ty ← rustType 64 f
  match ty with
  | .int .. | .bool .. =>
    let some el := ty.scalar? | throw "invalid buffer element"
    unless ty.valid && el.layout.size > 0 do throw "invalid buffer element layout"
    return el
  | _ => throw "expected an integer or boolean buffer element"

private def terminator (j : Json) : Except String Terminator := do
  match ← arr j with
  | [.str "resume"] => return .resume
  | [.str "return"] => return .ret
  | [.str "unreachable"] => return .unreachable
  | [.str "alloc_array",ty,n,dst,next] =>
    return .allocArray (← bufferElement ty) (← operand n) (← place dst) (← next.getNat?)
  | [.str "copy_array",src,dst,n,next] =>
    return .copyArray (← place src) (← place dst) (← operand n) (← next.getNat?)
  | [.str "free_array",ty,p,n,next] =>
    return .freeArray (← bufferElement ty) (← place p) (← operand n) (← next.getNat?)
  | [.str "atomic_rmw",.str name,h,v,p,n] =>
    let op : Rmw ← match name with
      | "swap" => pure .swap
      | "add" => pure .add
      | "sub" => pure .sub
      | _ => throw "unknown atomic update"
    return .atomicRmw op (← h.getNat?) (← operand v) (← place p) (← n.getNat?)
  | [.str "atomic_load",h,p,n] => return .atomicLoad (← h.getNat?) (← place p) (← n.getNat?)
  | [.str "atomic_store",h,v,n] => return .atomicStore (← h.getNat?) (← operand v) (← n.getNat?)
  | [.str "new_box",v,p,n] => return .newBox (← operand v) (← place p) (← n.getNat?)
  | [.str "drop",p,n] => return .drop (← place p) (← n.getNat?)
  | [.str "destroy",i,p,n] => return .destroy (← i.getNat?) (← place p) (← n.getNat?)
  | [.str "load_member",owner,f,dst,n] =>
    let (off,ty) ← memberField f
    return .loadMember (← place owner) off ty (← place dst) (← n.getNat?)
  | [.str "goto", target] => return .jump (← target.getNat?)
  | [.str "assert", p, target] => return .assert (← operand p) (← target.getNat?)
  | [.str "switch", v, cases, fallback] =>
    let alternatives ← many alternative cases
    unless (alternatives.map Prod.fst).Nodup do throw "duplicate switch case"
    return .switch (← operand v) alternatives (← fallback.getNat?)
  | [.str "call", i, args, dest, target] =>
    return .call (← i.getNat?) (← many argument args) (← destination dest) (← target.getNat?)
  | _ => throw "invalid MIR terminator"

private def block (j : Json) : Except String BasicBlock := do
  fields j ["statements","terminator"]
  return ⟨← many statement (← j.getObjVal? "statements"), ← terminator (← j.getObjVal? "terminator")⟩

private def loan (j : Json) : Except String Loan := do
  fields j ["id","region","issued","ends","activation"]
  return ⟨← (← j.getObjVal? "id").getNat?, ← opt Json.getNat? (← j.getObjVal? "region"),
    ← point (← j.getObjVal? "issued"), ← opt point (← j.getObjVal? "activation"),
    ← many point (← j.getObjVal? "ends")⟩

private def proofFormula : Json → Except String ProofFormula :=
  formula (fun | .read p => .ok p | _ => throw "a resource must name a visible place") proofTerm 128

private def member (j : Json) : Except String Svr.Spec.Member := do
  let [.str owner,.str name] ← arr j | throw "invalid proof module member"
  if name.isEmpty || name.contains "::" || name.contains "." then throw "expected a local member"
  return ⟨owner,name⟩

private def observation (j : Json) : Except String (Observation Place ProofTerm) := do
  match ← arr j with
  | [.str "buffer",f] => return .buffer (← bufferElement f)
  | [.str "array",f] => return .array (← bufferElement f)
  | [.str "allocation",f] =>
    let ty ← rustType 64 f
    let some el := ty.scalar? | throw "expected a scalar allocation"
    return .allocation el
  | [.str "member",off,f] =>
    let ty ← rustType 64 f
    let some el := ty.scalar? | throw "expected a scalar box field"
    unless ty.valid && el.layout.size > 0 do throw "invalid box field"
    return .member (← off.getNat?) el
  | [.str "address_limit"] => return .value (.num ((ScalarType.address false).hi + 1))
  | [.str "cells",p] => return .cells (← place p)
  | [.str "length",p] => return .length (← place p)
  | [.str "ghost",.str name] => return .ghost name
  | [.str "value",t] => return .value (← proofTerm t)
  | [.str "final",t] => return .finalValue (← proofTerm t)
  | [.str "result"] => return .result
  | [.str "unwound"] => return .unwound
  | [.str "result_or_zero"] => return .resultOrZero none
  | [.str "result_field_or_zero",i] => return .resultOrZero (some (← i.getNat?))
  | [.str "result_field",i] => return .resultField (← i.getNat?)
  | _ => throw "invalid observation of a program value"

private def predicateUse (j : Json) : Except String (Use Place ProofTerm) := do
  let [f,args] ← arr j | throw "invalid predicate application"
  return ⟨← member f, ← many observation args⟩

private def step (j : Json) : Except String (Option ProofTerm × ProofExpression) := do
  let [p, how] ← arr j | throw "invalid proof step"
  let goal ← opt proofTerm p
  match how with
  | .str "auto" => return (goal, .auto)
  | .str "hole" => return (goal, .hole)
  | _ =>
    match goal, ← arr how with
    | some _, [.str "theorem", .str owner, .str law, args, premises] =>
      return (goal,.lemma owner law (← many proofTerm args) (← many proofTerm premises))
    | none, [.str "checkpoint", f, rules] =>
      return (none, .checkpoint (← predicateUse f) (← many member rules))
    | none, [.str "spatial", p] => return (none, .spatial (← proofFormula p))
    | none, [.str "derive", .str owner, .str law, args, goal] =>
      return (none,.derive owner law (← many proofFormula args) (← proofFormula goal))
    | none, [.str "invariant", p] => return (none, .invariant (← proofFormula p))
    | none, [.str "decreases", r] => return (none, .decreases (← proofTerm r))
    | _, [.str "rule", .str name, args, premises] =>
      return (goal, .rule name (← many proofTerm args) (← many (opt proofTerm) premises))
    | _, [.str "exact", fact] => return (goal, .exact (← proofTerm fact))
    | _, _ => throw "invalid inline evidence"

private def assertion (j : Json) : Except String (PredicateClaim Place ProofTerm) := do
  match ← arr j with
  | [.str "contract",ns,f,g] =>
    return .contract (← many Json.getStr? ns) (← predicateUse f) (← predicateUse g)
  | [.str "invariant",ns,f,g] =>
    return .invariant (← many Json.getStr? ns) (← predicateUse f) (← opt predicateUse g)
  | _ => throw "invalid spatial specification"

private def script (j : Json) : Except String ProofSite := do
  match ← arr j with
  | [.str "assertion", p, visible, value, rules, steps] =>
    let site := Svr.Spec.PredicateSite.mk (← assertion value) (← many member rules)
    return ⟨← point p, ← many place visible, ← many step steps, none, some site⟩
  | [.str "proof", p, visible, steps] =>
    return ⟨← point p, ← many place visible, ← many step steps, none, none⟩
  | [.str "apply_spec", p, visible, steps, slot, places, inputs, returned] =>
    let call : CallProof := ⟨← slot.getNat?, ← many place places,
      ← many Json.getNat? inputs, ← many Json.getNat? returned⟩
    return ⟨← point p, ← many place visible, ← many step steps, some call, none⟩
  | _ => throw "invalid proof at MIR point"

private def graph (j : Json) : Except String CFG := do
  fields j ["blocks","signature","locals"]
  let locals ← many (rustType 128) (← j.getObjVal? "locals")
  unless locals.all RustType.localType do throw "unsupported local in scalar observation"
  return ⟨← abi (← j.getObjVal? "signature"),locals,← many block (← j.getObjVal? "blocks")⟩

structure Slot where
  mode : Correctness
  effect : HeapEffect
  signature : Svr.Rust.Signature
  requires : List Clause
  ensures : List Clause
  description : Json
  predicate : Option (PredicateClaim Place ProofTerm)
  implicitResources : Bool

def Slot.spatial (s : Slot) : Bool :=
  s.predicate.isSome || s.implicitResources || s.signature.transfersHeap

def Slot.libraries (s : Slot) : List String :=
  s.predicate.toList.flatMap fun p => (PredicateSite.mk p []).libraries

/-- Public interfaces for standalone client proofs use exactly the same
closed syntax as the slot descriptions in a checked program. -/
def slot (j : Json) : Except String Slot := do
  let claim := (j.getObjVal? "predicate").toOption
  let generated := (j.getObjVal? "implicit_resources").toOption
  if let some aut := generated then
    unless aut == .bool true && claim.isNone do throw "invalid implicit resource interface"
  let budget := (j.getObjVal? "heap_budget").toOption
  let count := (j.getObjVal? "allocation_bound").toOption
  if budget.isSome || count.isSome then
    unless claim.isSome || generated.isSome do throw "heap effects require a resource contract"
  fields j (["signature","requires","ensures","correctness"] ++
    generated.toList.map (fun _ => "implicit_resources") ++ count.toList.map (fun _ => "allocation_bound") ++
    claim.toList.map (fun _ => "predicate") ++ budget.toList.map (fun _ => "heap_budget"))
  let rank ← match budget with
    | none => pure 0
    | some value => do pure ((← value.getNat?) + 1)
  let effect : HeapEffect := ⟨rank,← count.mapM Json.getNat?⟩
  let layout ← abi (← j.getObjVal? "signature")
  let pre ← many (clause layout.inputs.length 128) (← j.getObjVal? "requires")
  let post ← many (clause (layout.inputs.length + layout.outputs.length) 128) (← j.getObjVal? "ensures")
  let predicate ← claim.mapM assertion
  if let some c := predicate then
    let .contract .. := c | throw "a public slot requires a function contract"
  return ⟨← correctness j, effect, layout, pre, post, j, predicate, generated.isSome⟩

/-- Compiler identities belong to the link step only. A standalone
client contains executable code, its declared clauses and proof points. -/
structure Procedure where
  requested : Correctness
  label : String
  cfg : CFG
  loans : Schedule
  proofs : List ProofSite
  decreases : Option Scalar
  requires : List Clause
  ensures : List Clause
  uses : List LogicalApplication
  contract : Json
  applications : Json
  source : Json
  operations : List (Nat × Slot)

def Procedure.spatial (f : Procedure) : Bool :=
  f.proofs.any (·.predicate.isSome) || f.cfg.declarations.any RustType.ownsHeap

structure Item extends Procedure where
  identity : String
  imports : List Callee
  evidence : Option Certificate

structure Client where
  code : Procedure
  slots : List Slot

structure Clients where
  libraries : List (String × Json)
  clients : List Client

structure Bundle where
  libraries : List (String × Json)
  functions : List Item

private def library (j : Json) : Except String (String × Json) := do
  let [.str owner, archive] ← arr j | throw "invalid program proof module"
  let path := owner.splitOn "::"
  unless path.length ≥ 2 && path.all (!·.isEmpty) do throw "invalid proof module path"
  return (owner, archive)

private def application (limit : Nat) (j : Json) : Except String LogicalApplication := do
  let [.str owner, .str id, args, expected] ← arr j | throw "invalid theorem application"
  if id.isEmpty || id.contains "::" then throw "expected a local theorem name"
  return ⟨owner, id, ← many (expression limit 128) args, ← opt law expected⟩

private def procedureFields (j : Json) := ["name","correctness","requires","ensures","using","body","loans","proofs","decreases"] ++
  if (j.getObjVal? "operations").isOk then ["operations"] else []

private def procedure (f : Json) : Except String Procedure := do
  let name ← (← f.getObjVal? "name").getStr?
  if name.isEmpty then throw "empty function name"
  let body ← f.getObjVal? "body"
  let cfg ← graph body
  let inputs := cfg.signature.inputs
  let outputs := cfg.signature.outputs
  let pre ← many (clause inputs.length 128) (← f.getObjVal? "requires")
  let post ← many (clause (inputs.length + outputs.length) 128) (← f.getObjVal? "ensures")
  let apps ← f.getObjVal? "using"
  let uses ← many (application inputs.length) apps
  let loans ← many loan (← f.getObjVal? "loans")
  let markers ← f.getObjVal? "proofs"
  let scripts ← many script markers
  let rank ← f.getObjVal? "decreases"
  let decreases ← opt (expression inputs.length 128) rank
  let predicate := (← arr markers).findSome? fun marker => do
    let [.str "assertion",_,_,claim,_,_] ← (arr marker).toOption | none
    guard ((← arr claim |>.toOption).head? == some (.str "contract"))
    return claim
  let requested ← correctness f
  let contract := Json.mkObj <| predicate.toList.map (fun p => ("predicate",p)) ++ [
    ("correctness", modeJson requested), ("signature", ← body.getObjVal? "signature"),
    ("requires", ← f.getObjVal? "requires"), ("ensures", ← f.getObjVal? "ensures")]
  let source := Json.mkObj [
    ("body", body), ("decreases", rank),
    ("loans", ← f.getObjVal? "loans"), ("proofs", ← f.getObjVal? "proofs")]
  let operations ← match f.getObjVal? "operations" with
    | .ok entries => do
      (← arr entries).mapM fun entry => do
        let [i,s] ← arr entry | throw "invalid operation parameter"
        let op ← slot s
        if op.signature.parameters.any (fun t => match t with | .operation _ => true | _ => false) then
          throw "an operation cannot require another operation"
        return (← i.getNat?, op)
    | .error _ => pure []
  -- A pointer slot is mandatory. An FnMut slot shares its ABI argument
  -- with the environment loan threaded through each callback invocation.
  let params := cfg.signature.parameters.zipIdx.filterMap fun (t,i) =>
    match t with
    | .operation _ => some i
    | .pointer _ .exclusive (.product _ none (_ :: _) false) =>
      if operations.any (fun (j,op) => j == i && op.signature.parameters.head? == some t)
      then some i else none
    | _ => none
  unless operations.map Prod.fst == params do throw "operation contracts differ from Rust parameters"
  return ⟨requested, name, cfg, loans, scripts, decreases, pre, post, uses, contract, apps, source, operations⟩

private def header (j : Json) (key : String) : Except String (List (String × Json)) := do
  fields j ["format","libraries",key]
  unless (← j.getObjVal? "format") == .str programFormat do throw "wrong program version"
  let libraries ← many library (← j.getObjVal? "libraries")
  unless (libraries.map Prod.fst).Nodup do throw "duplicate proof module"
  return libraries

def Procedure.libraries (f : Procedure) : List String :=
  f.operations.flatMap (fun op => op.2.libraries) ++ f.uses.map LogicalApplication.owner ++ f.proofs.flatMap fun p =>
    (p.predicate.map (·.libraries)).getD [] ++ p.steps.flatMap fun
      | (_, .derive owner ..) | (_, .lemma owner ..) => [owner]
      | (_, .checkpoint claim rules) => claim.fn.owner :: rules.map Svr.Spec.Member.owner
      | _ => []

private def validate (libs : List (String × Json)) (fs : List Procedure) (extra : List String := []) : Except String Unit := do
  if fs.isEmpty then throw "empty program"
  unless (fs.map Procedure.label).Nodup do throw "duplicate function"
  let used := fs.flatMap Procedure.libraries ++ extra
  unless libs.all (fun lib => used.contains lib.1) do throw "unused proof module"

def decode (data : String) : Except String Bundle := do
  let j ← Json.parse data
  let libraries ← header j "functions"
  let mut seen : List Item := []
  for f in ← arr (← j.getObjVal? "functions") do
    fields f (["identity","imports","evidence"] ++ procedureFields f)
    let id ← definitionId (← f.getObjVal? "identity")
    if seen.any (·.identity == id) then throw "duplicate rustc definition identity"
    let imports ← many Callee.decode (← f.getObjVal? "imports")
    unless imports.Nodup do throw "duplicate call slot"
    let evidence ← opt Certificate.decode (← f.getObjVal? "evidence")
    seen := ⟨← procedure f, id, imports, evidence⟩ :: seen
  let functions := seen.reverse
  validate libraries (functions.map Item.toProcedure)
  return ⟨libraries, functions⟩

def decodeClients (data : String) : Except String Clients := do
  let j ← Json.parse data
  let libraries ← header j "clients"
  let clients ← (← arr (← j.getObjVal? "clients")).mapM fun f => do
    fields f ("slots" :: procedureFields f)
    return Client.mk (← procedure f) (← many slot (← f.getObjVal? "slots"))
  validate libraries (clients.map Client.code) (clients.flatMap fun c => c.slots.flatMap Slot.libraries)
  return ⟨libraries, clients⟩

end Input
end Svr.Protocol
