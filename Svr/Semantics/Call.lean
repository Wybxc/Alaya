import Svr.Semantics.State

namespace Svr.Semantics
open Svr.Rust

structure FetchState where
  storage : Storage
  events : Events := []

abbrev Decode := StateT FetchState (Except String)

def emit (e : Event) : Decode Unit :=
  modify fun f => {f with events := f.events ++ [e]}

def nextEdge (pc : Point) (refs : Refs) : Decode Edge := do
  return ⟨⟨pc,refs,(← get).storage⟩,[]⟩

/-- Drop flags refer to initialized positions. The fields of a record
with `Drop` cannot be consumed independently. -/
def Storage.hasValue (s : Storage) (base : Nat) (ty : RustType) : Bool :=
  (List.range' base ty.scalars.length).any s.initialized.contains

def Storage.hasDestructor (s : Storage) (base : Nat) (ty : RustType) : Bool :=
  ty.dropSlots.any fun i => s.initialized.contains (base+i)

def locate (b : Body) (refs : Refs) (kind : Access) (p : Place) : Decode Located := do
  let storage := (← get).storage
  let x ← resolve b storage refs p (kind == .move)
  if kind == .atomic then
    unless x.type.isAtomic && x.type.valid && p == .indirect p.local &&
        b.cfg.declarations[p.local]?.any RustType.sharedRef do
      throw "expected a shared atomic integer"
  else if x.type.isAtomic then
    throw "ordinary access to an atomic field"
  if kind != .read && kind != .atomic && (b.cfg.declarations[p.local]?.any RustType.sharedRef) then
    throw "exclusive access through a shared reference"
  let width := x.type.scalars.length
  if kind == .write then
    if storage.hasDestructor x.base x.type then
      throw "overwriting a record requires its destructor"
    if x.type.projectedRoot?.isNone && x.type.scalars.zipIdx.any (fun (t,i) => t.isOwner && storage.initialized.contains (x.base+i)) then
      throw "overwriting an owner requires a checked drop or a move"
    modify fun f => {f with storage := storage.written b.fields.length x.base width}
  else
    storage.check x.base width
    if kind == .move then
      if x.view.holder.isSome || x.base < b.cfg.signature.ownedTypes.length then
        throw "cannot move out of a borrowed place"
      modify fun f => {f with storage := storage.taken x.base width}
  if width > 0 then emit (.access kind x.view x.base width)
  return x

private def expression {α P : Type} (lower : α → Op) (load : P → Decode Located) :
    PlaceExpr α P → Decode Scalar
  | .unit => throw "expected a scalar operand"
  | .num n => pure (.num n)
  | .read p => do
    let x ← load p
    unless x.type.scalars.length == 1 do throw "expected a scalar place"
    return .slot x.base
  | .bin op a c => do return .bin (lower op) (← expression lower load a) (← expression lower load c)

def readExpr {α : Type} (lower : α → Op) (b : Body) (refs : Refs) : PlaceExpr α → Decode Scalar :=
  expression lower (locate b refs .read)

def useOperand (b : Body) (refs : Refs) : OperandPlace → Decode Located
  | .copy p => do
    let x ← locate b refs .read p
    if x.type.containsDestructor || x.type.scalars.any ScalarType.isAddress then throw "cannot copy an owned pointer"
    return x
  | .move p => do
    let x ← locate b refs .move p
    if x.type.containsDestructor || x.type.scalars.any ScalarType.isAddress then throw "an owner requires an owning destination"
    return x

def operand (b : Body) (refs : Refs) : Operand → Decode Scalar :=
  expression TestOp.toOp (useOperand b refs)

def readValue (b : Body) (refs : Refs) : Operand → Decode (List Scalar)
  | .unit => pure []
  | .read p => do
    let x ← useOperand b refs p
    return (List.range' x.base x.type.scalars.length).map Scalar.slot
  | e => do return [← operand b refs e]

/-- An aggregate move preserves the full nominal type. A single box can
also change nullability via Some or its checked elimination. -/
private def component (b : Body) (refs : Refs) (ty : RustType) (value : Operand) :
    Decode (List Scalar) := do
  if ty.projectedRoot?.isSome then throw "a projected loan cannot be moved as an owner"
  unless ty.containsDestructor || ty.scalars.any ScalarType.isAddress do
    let fields ← readValue b refs value
    unless fields.length == ty.scalars.length do throw "incompatible field width"
    return fields
  match value with
  | .num 0 =>
    match ty with
    | .dataPtr .. | .boxed _ _ true _ => return [.num 0]
    | _ => throw "null Box"
  | .read (.copy p) =>
    let x ← locate b refs .read p
    if ty.containsDestructor || ty.scalars.any ScalarType.isOwner then throw "expected a moved owner or None"
    unless x.type == ty do throw "cannot change the raw pointer type on copy"
    return (List.range' x.base x.type.scalars.length).map Scalar.slot
  | .read (.move p) =>
    let x ← locate b refs .move p
    if x.type == ty then return (List.range' x.base x.type.scalars.length).map Scalar.slot
    let .boxed _ name _ payload := ty | throw "incompatible aggregate owner"
    let .boxed _ other _ content := x.type | throw "expected an owned pointer"
    unless name == other && content == payload do throw "different owned pointee types"
    return [.slot x.base]
  | _ => throw "expected a moved owner or None"

/-- Constructors consume one operand per declared field, in order, so a
second move of a field observes the first move's initialization change. -/
def readFor (b : Body) (refs : Refs) (ty : RustType) (args : List Operand) : Decode (List Scalar) := do
  unless ty.containsDestructor || ty.scalars.any ScalarType.isAddress do
    return (← args.mapM (readValue b refs)).flatten
  if let .product _ _ fs _ := ty then
    if let [.read arg] := args then
      let p := match arg with | .copy p | .move p => p
      let x ← resolve b (← get).storage refs p
      if x.type == ty then return ← component b refs ty (.read arg)
    unless fs.length == args.length do throw "expected one operand per field"
    let parts ← (fs.zip args).mapM fun ((_,field),a) => component b refs field a
    return parts.flatten
  let [value] := args | throw "expected one owner operand"
  component b refs ty value

def register (b : Body) (h : Nat) (kind : PointerKind) : Decode RustType := do
  (← get).storage.require h true
  let some (.pointer _ mode ty) := b.cfg.declarations[h]? | throw s!"expected pointer _{h}"
  if mode != kind then throw "wrong pointer kind"
  return ty

/-- Resolve the origin of a slice descriptor. The reference register
names its length slot. The data pointer is always projected from the same
parameter in the activation's separate table of slice bases. -/
def sliceLocation (b : Body) (refs : Refs) (h : Nat) : Decode (Nat × Located) := do
  let abi := b.cfg.signature
  let some ty := b.cfg.declarations[h]? | throw "expected a slice"
  unless ty.element?.isSome && h != 0 do throw "expected a slice"
  let storage := (← get).storage
  let view : View := if h ≤ abi.parameters.length then ⟨none,b.cfg.base h⟩ else ⟨some h,0⟩
  let base ← address storage refs view 1
  storage.check base 1
  let some i := (List.range abi.parameters.length).find? fun j =>
    b.cfg.base (j+1) == base && abi.parameters[j]?.any (·.lendsSlice ty)
    | throw "slice descriptor has no matching input"
  return ((abi.parameters.take i |>.filterMap RustType.element?).length,⟨view,base,ty⟩)

def slice (b : Body) (refs : Refs) (h : Nat) (i : Scalar) (kind : Access := .read) :
    Decode Index := do
  let (slot,x) ← sliceLocation b refs h
  let some el := x.type.element? | throw "expected a slice"
  if x.type.sharedRef && kind != .read then throw "write through a shared slice"
  emit (.access kind x.view x.base 1)
  return ⟨.fixed (.slice slot),el,.slot x.base,i⟩

/-- The shadow register of a heap projection names the *lending root*.
The real pointer observation is stored separately, including the null niche.
Each use consults both the lifetime protocol and the native root register. -/
def projectionRoot (b : Body) (refs : Refs) (holder : Nat) (kind : Access) :
    Decode Nat := do
  let some t := b.cfg.declarations[holder]? | throw "unknown projection"
  let some root := t.projectedRoot? | throw "expected a projected loan"
  let state := (← get).storage
  let view : View := ⟨some holder,0⟩
  let width := root.scalars.length
  let base ← address state refs view width
  unless (b.fields.drop base).take width == root.scalars do throw "incompatible lending root"
  state.check base width
  emit (.access kind view base width)
  return base

/-- Bind one whole argument per MIR operand. Only here is an aggregate
enumerated for the public mathematical relation. The implementation lends
addresses for the reference arguments. -/
def bindCall (b : Body) (refs : Refs) (slot : Nat) (args : List Argument)
    (dest : Destination) (next : Nat) : Decode Action := do
  let some abi := b.imports[slot]? | throw "unknown call slot"
  unless args.length == abi.parameters.length do throw "incompatible call arity"
  let mut xs := []
  let mut lent := []
  let mut holders := []
  let mut bases := []
  let mut exclusive := []
  for (arg,ty) in args.zip abi.parameters do
    match arg with
    | .value a =>
      if ty.pointee?.isSome || ty.element?.isSome then throw "expected a loan argument"
      let values ← readFor b refs ty [a]
      unless values.length == ty.scalars.length do throw "incompatible value argument"
      if let .read p := a then
        let x ← resolve b (← get).storage refs p.place
        unless x.type == ty do throw "incompatible value argument type"
      xs := xs ++ values
    | .loan h shared =>
      if shared != ty.sharedRef then throw "loan kind differs from signature"
      if ty.element?.isSome then
        let (slot,x) ← sliceLocation b refs h
        unless x.type == ty do throw "incompatible slice argument"
        -- Shared descriptors may name the same allocation. The spatial
        -- call rule still projects both arguments to the very same cells.
        if bases.contains slot && (!shared || exclusive.contains slot) then
          throw "overlapping mutable slice arguments"
        if !shared then exclusive := slot :: exclusive
        emit (.access (if shared then .read else .lend) x.view x.base 1)
        bases := bases ++ [slot]
        xs := xs ++ [.slot x.base]
        continue
      unless (b.cfg.declarations[h]?.any (· == ty)) do throw "incompatible reference type"
      let field ← locate b refs (if ty.target.isAtomic then .atomic else if shared then .read else .lend) (.indirect h)
      unless ty.reference && ty.target == field.type do throw "incompatible borrowed type"
      let indices := List.range' field.base field.type.scalars.length
      if indices.any lent.contains then
        throw (if shared then "overlapping loans require a shared ABI view" else "overlapping mutable arguments")
      lent := lent ++ indices
      holders := h :: holders
      xs := xs ++ indices.map Scalar.slot
  let pc : Point := ⟨next,0⟩
  match dest with
  | .reference dst =>
    let [src] := holders | throw "ambiguous returned reference"
    unless abi.returnsRef && (← register b dst .exclusive) == abi.result.target do
      throw "unexpected returned reference"
    let storage := (← get).storage
    let choices ← abi.projections.mapM fun i => do
      let moved ← relocate storage refs src dst (some i)
      return ((i : Int), ⟨⟨pc, moved, storage⟩, [.transfer src dst (some i)]⟩)
    return .call slot xs ⟨lent,0,[],.pointer dst choices,bases⟩
  | .outcome dst flag dispatch cleanup =>
    unless b.cfg.signature.mayUnwind && abi.unwindResult do
      throw "expected an unwind-aware call with a plain result"
    if !abi.mayUnwind then
      let dest ← locate b refs .write dst
      unless dest.type == abi.result do throw "incompatible return type"
      return .call slot xs ⟨lent,dest.base,dest.type.scalars,.direct (← nextEdge pc refs),bases⟩
    -- The call writes a private tagged observation. Validate the dispatch
    -- and the unique normal copy before allowing it to reach a Rust place.
    let some ⟨[],.switch (.read (.copy p)) [(0,n)] other⟩ := b.cfg.blocks[dispatch]?
      | throw "invalid unwind dispatch"
    unless p == .direct flag && flag > b.cfg.signature.parameters.length &&
        flag != dst.local && other == cleanup do throw "incorrect unwind branches"
    let out ← locate b refs .write p
    unless out.type == .bool ⟨1,1⟩ do throw "expected a boolean outcome slot"
    if abi.result.scalars.isEmpty then
      unless n == next && (← locate b refs .write dst).type == abi.result do
        throw "incompatible unit destination or unwind branch"
    else
      let some ⟨[.assign target [.read (.copy payload)]],.jump cont⟩ := b.cfg.blocks[n]?
        | throw "missing normal result delivery"
      unless n != cleanup && cont == next && target == dst && payload == .direct (flag+1) &&
          payload.local != dst.local do throw "incorrect normal result delivery"
      let tmp ← locate b refs .write payload
      let target ← resolve b (← get).storage refs dst
      unless tmp.base == out.base + 1 && tmp.type == abi.result && target.type == abi.result do
        throw "incompatible unwind payload"
    let edge ← nextEdge ⟨dispatch,0⟩ refs
    return .call slot xs ⟨lent,out.base,abi.resultTypes,.direct edge,bases⟩
  | .value dst =>
    if abi.mayUnwind then throw "caller cannot discard an unwind outcome"
    if abi.returnsRef then throw "lost returned reference"
    if let .never _ := abi.result then
      -- MIR has no return edge. A hypothetical return goes to a fault
      -- with no destination write. Only the checked signature can prove
      -- that continuation unreachable.
      unless dst.projection.isEmpty && b.cfg.declarations[dst.local]? == some abi.result do
        throw "expected a never destination"
      let some ⟨[],.unreachable⟩ := b.cfg.blocks[next]? | throw "expected no return edge"
      return .call slot xs ⟨lent,0,[],.direct (← nextEdge pc refs),bases⟩
    let result ← locate b refs .write dst
    unless result.type == abi.result do throw "incompatible return type"
    if abi.result.optionalLoan then
      let [src] := holders | throw "ambiguous projected loan"
      unless dst.projection.isEmpty && dst.local > b.cfg.signature.parameters.length &&
          abi.result.projectedRoot? == some (← register b src .exclusive) do
        throw "invalid projected loan destination"
      let storage := (← get).storage
      let moved ← relocate storage refs src dst.local none
      let edge : Edge := ⟨⟨pc,moved,storage⟩,[.transfer src dst.local none]⟩
      return .call slot xs ⟨lent,result.base,result.type.scalars,.direct edge,bases⟩
    return .call slot xs ⟨lent,result.base,result.type.scalars,.direct (← nextEdge pc refs),bases⟩

mutual
  /-- The verifier reconstructs drop glue from the type, independent of
  which calls the compiler submitted. Offsets do not determine the order. -/
  private def dropOrder (place : Place) : RustType → List Place
    | .boxed .. => [place]
    | .product _ _ fs d => (if d then [place] else []) ++ dropChildren place 0 fs
    | _ => []

  private def dropChildren (p : Place) (i : Nat) : List (Nat × RustType) → List Place
    | [] => []
    | (_,t) :: rest => dropOrder (p.field i) t ++ dropChildren p (i+1) rest
end

/-- A record stays initialized while its compiled drop glue runs.
Only the pending fields are accessible before retirement. A borrowed
record has one more obligation, a whole-value replacement. -/
def beginDrop (b : Body) (refs : Refs) (p : Place) (x : Located) : Decode Bool := do
  let storage := (← get).storage
  let (owner,remaining) ← match storage.pending with
    | none => do
      if !storage.hasValue x.base x.type then return false
      let todo := (dropOrder p x.type).drop 1
      if todo.isEmpty && x.view.holder.isNone then
        let _ ← locate b refs .move p
        return true
      if x.view.holder.isNone then
        let _ ← resolve b storage refs p true
        if x.base < b.cfg.signature.ownedTypes.length then throw "cannot drop a borrowed field"
      pure (p,todo)
    | some task => do
      let expected :: rest := task.remaining | throw "missing replacement move after drop"
      unless p == expected do throw "invalid field destructor order"
      pure (task.owner,rest)
  let _ ← locate b refs .lend p
  let root ← resolve b storage refs owner
  let after := if remaining.isEmpty && root.view.holder.isNone then
      {(storage.taken root.base root.type.scalars.length) with pending := none}
    else {storage with pending := some ⟨owner,remaining⟩}
  modify fun f => {f with storage := after}
  return true

/-- Invoke the compiler-selected `Drop::drop(&mut self)` on the same
physical locations. Its return has unit type. No NLL loan is fabricated
for the compiler's implicit receiver. -/
def bindDestroy (b : Body) (refs : Refs) (slot : Nat) (place : Place)
    (next : Nat) : Decode Action := do
  let some abi := b.imports[slot]? | throw "unknown destructor slot"
  let storage := (← get).storage
  let x ← resolve b storage refs place
  unless !abi.mayUnwind && x.type.hasDestructor && x.type.valid &&
      abi.parameters == [.pointer ⟨8,8⟩ .exclusive x.type] &&
      abi.result == .product ⟨0,1⟩ none [] do
    throw "incompatible destructor or receiver"
  unless ← beginDrop b refs place x do return .jump (← nextEdge ⟨next,0⟩ refs)
  let fields := List.range' x.base x.type.scalars.length
  return .call slot (fields.map Scalar.slot) ⟨fields,0,[],.direct (← nextEdge ⟨next,0⟩ refs),[]⟩

def finish (b : Body) (refs : Refs) (unwound : Bool := false) : Decode Action := do
  let sig := b.cfg.signature
  if unwound && !sig.mayUnwind then throw "unexpected unwind exit"
  let mut result := []
  if sig.mayUnwind then
    unless sig.unwindResult do throw "unsupported unwind result"
    if unwound then
      -- The Rust return place may be uninitialized on a cleanup edge.
      result := .num 1 :: List.replicate sig.result.scalars.length (.num 0)
    else
      let x ← locate b refs .read (.direct 0)
      result := .num 0 :: (List.range' x.base x.type.scalars.length).map Scalar.slot
  else if sig.returnsRef then
    let [r] := sig.bindings | throw "ambiguous returned loan"
    let some view := refs.find? (·.holder == 0) | throw "missing returned reference"
    unless view.width == 1 && r.base ≤ view.base && view.base < r.base + r.width do
      throw "returned loan escapes its owner"
    let target ← locate b refs .lend (.indirect 0)
    let index := target.base - r.base
    unless index ∈ sig.projections do throw "incompatible returned field"
    result := [.num index]
  else
    if sig.result.optionalLoan && refs.any (·.holder == 0) then
      let [root] := sig.bindings | throw "ambiguous projected loan"
      unless (← projectionRoot b refs 0 .lend) == root.base do
        throw "projected loan escapes its owner"
    let x ← locate b refs .read (.direct 0)
    result := (List.range' x.base x.type.scalars.length).map Scalar.slot
  let storage := (← get).storage
  for (ty,id) in b.cfg.declarations.zipIdx do
    if id != 0 && storage.hasDestructor (b.cfg.base id) ty then
      throw "undischarged destructor at return"
  let out := b.cfg.base 0
  if b.fields.any ScalarType.isOwner then
    for i in storage.initialized do
      if sig.ownedTypes.length ≤ i && (i < out || out + sig.result.scalars.length ≤ i) &&
          b.fields[i]?.any ScalarType.isOwner then
        let temporary := b.cfg.locals.zipIdx.any fun (ty,k) =>
          ty.projectedRoot?.isSome && b.cfg.base (sig.parameters.length+k+1) == i
        unless temporary do throw "live owner at return"
  storage.check 0 sig.ownedTypes.length
  return .ret (result ++ (List.range sig.ownedTypes.length).map Scalar.slot)

end Svr.Semantics
