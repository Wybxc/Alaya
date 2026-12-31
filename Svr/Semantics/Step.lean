import Svr.Semantics.Call
import Svr.Semantics.Atomic
import Svr.Semantics.Radium.Copy

/-! Fetch a typed place operation from one MIR point. Executing it
consumes the current physical memory and returns its successor. Neither
function consults borrow checker facts, propositions or proof scripts. -/
namespace Svr.Semantics
open Svr.Rust

private def changeStorage (b : Body) (pc : Point) (refs : Refs) (id : Nat) (live : Bool) :
    Decode Action := do
  let some t := b.cfg.declarations[id]? | throw "invalid storage marker"
  unless b.cfg.signature.parameters.length < id do throw "storage marker outside the local frame"
  let base := b.cfg.base id
  let width := t.scalars.length
  let old := (← get).storage
  if old.hasDestructor base t then
    throw "retiring a record without calling its destructor"
  if t.projectedRoot?.isNone && t.scalars.zipIdx.any (fun (ty,i) => ty.isOwner && old.initialized.contains (base+i)) then
    throw "retiring a live owner without a checked drop"
  modify fun f => {f with storage := f.storage.change id base width live}
  if t.pointee?.isSome || t.element?.isSome then
    let kept := if live then refs.filter (·.holder != id) else refs
    return .clear base 0 (← nextEdge pc kept)
  let refs := if t.projectedRoot?.isSome && live then refs.filter (·.holder != id) else refs
  let kept := if width == 0 then refs else forget refs base width
  return .clear base width (← nextEdge pc kept)

private def borrowAddress (b : Body) (refs : Refs) (holder : Nat) (src : Place) (kind : PointerKind) :
    Decode Located := do
  let storage := (← get).storage
  let x ← resolve b storage refs src
  let target ← register b holder kind
  if kind != .shared && b.cfg.declarations[src.local]?.any RustType.sharedRef then
    throw "exclusive borrow through a shared reference"
  if x.type.scalars.isEmpty || target != x.type then throw "invalid borrowed place"
  storage.check x.base x.type.scalars.length
  return x

private def scalarName : RustType → Option String
  | .bool _ => some "bool"
  | .int _ n => some (match n with
    | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64" | .i128 => "i128" | .isize => "isize"
    | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64" | .u128 => "u128" | .usize => "usize")
  | _ => none

/-- Projecting an owned field requires access to the box root and a
separate cell at the computed address. The latter is checked on the
physical heap and accounted for by the spatial load/store rule. -/
private def memberIndex (b : Body) (refs : Refs) (p : Place) (off : Nat)
    (field : RustType) (access : Access) : Decode Index := do
  let some ty := field.scalar? | throw "expected a scalar box field"
  if let some (.projected _ _ el false) := b.cfg.declarations[p.local]? then
    unless p == .indirect p.local && off == 0 && field.valid && scalarName field == some el do
      throw "wrong field type for projected loan"
    let base ← projectionRoot b refs p.local access
    return ⟨.fixed (.member 0 ty),ty,.num ((ScalarType.address false).hi + 1),.slot base⟩
  let x ← locate b refs access p
  let .boxed _ _ false payload := x.type | throw "expected a nonnull box"
  if let some inner := payload then
    unless off == 0 && ty == inner do throw "invalid scalar box projection"
  unless field.valid && ty.layout.size > 0 && off % ty.layout.align == 0 &&
      off + ty.layout.size < 2^63 do throw "invalid box field layout"
  return ⟨.fixed (.member off ty),ty,.num ((ScalarType.address false).hi + 1),.slot x.base⟩

/-- A data pointer is a copyable address. The operation reads it, then
requires the actual selected cell. The bound is a limit on displacement,
not permission to access any byte. Physical reads retain provenance. -/
private def indexed (b : Body) (refs : Refs) (base : IndexBase) (i : Scalar)
    (kind : Access) : Decode Index := do
  match base with
  | .slice h => slice b refs h i kind
  | .element h =>
    let x ← locate b refs .read (.direct h)
    let .elementLoan _ _ ty false := x.type | throw "expected a borrowed element"
    let _ ← projectionRoot b refs h kind
    unless i matches .num 0 do throw "an element loan covers one cell"
    return ⟨.buffer (.slot x.base) ty,ty,.num 1,i⟩
  | .buffer p =>
    let x ← locate b refs .read p
    let .dataPtr _ wr ty := x.type | throw "expected a scalar data pointer"
    unless x.type.valid && (wr || kind == .read) do throw "invalid or read-only data pointer"
    return ⟨.buffer (.slot x.base) ty,ty,.num (Int.ofNat (2^63 / ty.layout.size)),i⟩

private def statement (b : Body) (p : Point) (refs : Refs) (s : Statement) : Decode Action := do
  let pc : Point := ⟨p.block,p.statement + 1⟩
  match s with
  | .nop | .marker => return .jump (← nextEdge pc refs)
  | .live id => changeStorage b pc refs id true
  | .dead id => changeStorage b pc refs id false
  | .isNull dest src =>
    let x ← locate b refs .read src
    let .dataPtr .. := x.type | throw "null test requires a raw pointer"
    let y ← locate b refs .write dest
    unless y.type == .bool ⟨1,1⟩ do throw "expected a boolean for null test"
    let test := Scalar.bin .sameAddress (.slot x.base) (.num 0)
    return .assign y.base y.type.scalars (.fields [test]) (← nextEdge pc refs)
  | .castPointer dest src =>
    let x ← locate b refs .read src
    let y ← locate b refs .write dest
    let .dataPtr _ writable _ := x.type | throw "cast requires a raw pointer"
    let .dataPtr _ mutable _ := y.type | throw "expected raw pointer destination"
    unless x.type.valid && y.type.valid && (!mutable || writable) do throw "invalid raw pointer cast"
    return .assign y.base [.rawAddress] (.fields [.slot x.base]) (← nextEdge pc refs)
  | .assign dest es =>
    let place ← resolve b (← get).storage refs dest
    if place.type.optionalLoan then
      let [.num 0] := es | throw "expected a checked projection or None"
      unless dest == .direct 0 && !refs.any (·.holder == 0) do throw "invalid None destination"
      let dst ← locate b refs .write dest
      return .assign dst.base dst.type.scalars (.fields [.num 0]) (← nextEdge pc refs)
    let xs ← readFor b refs place.type es
    if (← get).storage.pending.isSome then
      -- The pending operation check permits only the replacement move.
      modify fun f => {f with storage :=
        {(f.storage.taken place.base place.type.scalars.length) with pending := none}}
    let dst ← locate b refs .write dest
    let types := dst.type.scalars
    unless xs.length == types.length do throw "incompatible assignment width"
    return .assign dst.base types (.fields xs) (← nextEdge pc refs)
  | .isSome dest source =>
    let x ← locate b refs .read source
    unless x.type.optionalLoan do
      let .boxed _ _ true _ := x.type | throw "expected an optional pointer"
      pure ()
    let dst ← locate b refs .write dest
    unless dst.type == .int ⟨8,8⟩ .isize do throw "expected an isize discriminant"
    return .assign dst.base dst.type.scalars (.fields [.bin .ne (.slot x.base) (.num 0)]) (← nextEdge pc refs)
  | .readMember dest owner off field =>
    if field.scalar?.any ScalarType.isAddress then throw "cannot copy an owned field"
    let src ← memberIndex b refs owner off field .read
    let dst ← locate b refs .write dest
    unless dst.type == field do throw "wrong destination type for box field"
    return .loadIndex dst.base src (← nextEdge pc refs)
  | .storeMember owner off field value =>
    if field.scalar?.any ScalarType.isAddress &&
        !(p.statement == 0 && b.cfg.ownerWrite p.block owner off field) then
      throw "overwriting an owned field requires a preceding take or drop"
    let [v] ← readFor b refs field [value] | throw "expected a single field"
    let dst ← memberIndex b refs owner off field .lend
    return .storeIndex dst v (← nextEdge pc refs)
  | .sliceLen dest h =>
    let src ← slice b refs h (.num 0)
    let dst ← locate b refs .write dest
    unless dst.type == .int ⟨8,8⟩ .usize do throw "expected a usize length"
    return .assign dst.base dst.type.scalars (.fields [src.length]) (← nextEdge pc refs)
  | .loadIndex dest h index =>
    let src ← indexed b refs h (← operand b refs index) .read
    let dst ← locate b refs .write dest
    unless dst.type.scalars == [src.element] do throw "wrong element type in indexed load"
    return .loadIndex dst.base src (← nextEdge pc refs)
  | .storeIndex h index value =>
    let v ← operand b refs value
    let dst ← indexed b refs h (← operand b refs index) .write
    return .storeIndex dst v (← nextEdge pc refs)
  | .arithmetic dest op lhs rhs flag =>
    let a ← operand b refs lhs
    let b' ← operand b refs rhs
    let dst ← locate b refs .write dest
    let types := dst.type.scalars
    unless types.length == (if flag then 2 else 1) &&
        types.head?.any (·.validity == .integer) do throw "expected integer arithmetic"
    if flag && !(types[1]?.any (·.validity == .boolean)) then throw "expected a boolean overflow flag"
    return .assign dst.base types (.arithmetic op a b' flag) (← nextEdge pc refs)
  | .borrow h src =>
    let some ty := b.cfg.declarations[h]? | throw "unknown borrow destination"
    let x ← if ty.element?.isSome then do
        unless src.projection.isEmpty && b.cfg.signature.parameters.length < h do
          throw "invalid slice reborrow"
        (← get).storage.require h true
        let (_,x) ← sliceLocation b refs src.local
        unless x.type.lendsSlice ty do throw "slice reborrow changes element type or gains write access"
        pure x
      else borrowAddress b refs h src (if ty.sharedRef then .shared else .exclusive)
    let w := x.type.scalars.length
    emit (.reserve p h x.view x.base w ty.sharedRef)
    return .jump (← nextEdge pc (install refs ⟨.borrowed p,h,x.base,w⟩))
  | .lendIndex h root base i =>
    let .buffer pbase := base | throw "expected a raw buffer"
    let x ← locate b refs .read pbase
    let .dataPtr _ true el := x.type | throw "expected a mutable buffer"
    let lender ← register b root .exclusive
    let idx ← operand b refs i
    let dest ← locate b refs .write (.direct h)
    unless dest.type == .elementLoan ⟨8,8⟩ lender el false do throw "wrong lending root or element"
    let storage := (← get).storage
    let w := lender.scalars.length
    let view : View := ⟨some root,0⟩
    let start ← address storage refs view w
    storage.check start w
    emit (.reserve p h view start w false)
    return .formIndex dest.base el (.slot x.base) idx
      (← nextEdge pc (install refs ⟨.borrowed p,h,start,w⟩))
  | .borrowPrefix h src =>
    if let some ty@(.elementLoan _ owner _ false) := b.cfg.declarations[h]? then
      let x ← locate b refs .read (.direct src)
      let y ← locate b refs .write (.direct h)
      unless x.type == ty do throw "incompatible element reborrow"
      let w := owner.scalars.length
      let view : View := ⟨some src,0⟩
      let start ← address (← get).storage refs view w
      (← get).storage.check start w
      emit (.reserve p h view start w false)
      return .assign y.base y.type.scalars (.fields [.slot x.base])
        (← nextEdge pc (install refs ⟨.borrowed p,h,start,w⟩))
    let some ty@(.projected _ _ _ false) := b.cfg.declarations[h]?
      | throw "expected a projected loan"
    let storage := (← get).storage
    storage.require h true
    let some fromTy := b.cfg.declarations[src]? | throw "unknown lending root"
    unless fromTy == ty || (!fromTy.sharedRef && fromTy.pointee? == ty.projectedRoot? &&
        fromTy.reference) do throw "wrong lending root"
    let view : View := ⟨some src,0⟩
    let base ← address storage refs view 1
    storage.check base 1
    emit (.reserve p h view base 1 false)
    let next ← nextEdge pc (install refs ⟨.borrowed p,h,base,1⟩)
    return .guard (.bin .ne (.slot base) (.num 0)) next
  | .pack src =>
    if let some (.elementLoan l owner el false) := b.cfg.declarations[src]? then
      unless b.cfg.signature.result == .elementLoan l owner el true do throw "wrong element result"
      let _ ← projectionRoot b refs src .lend
      let x ← locate b refs .read (.direct src)
      let y ← locate b refs .write (.direct 0)
      emit (.transfer src 0 none)
      let moved ← relocate (← get).storage refs src 0 none
      return .assign y.base y.type.scalars (.fields [.slot x.base]) (← nextEdge pc moved)
    let some (.projected l root el false) := b.cfg.declarations[src]?
      | throw "expected a projected loan"
    unless b.cfg.signature.result == .projected l root el true do throw "wrong projection result"
    let base ← projectionRoot b refs src .lend
    let dst ← locate b refs .write (.direct 0)
    emit (.transfer src 0 none)
    let moved ← relocate (← get).storage refs src 0 none
    return .assign dst.base dst.type.scalars (.fields [.slot base]) (← nextEdge pc moved)
  | .unpack src dst =>
    let x ← locate b refs .move (.direct src)
    if let .elementLoan l owner el true := x.type then
      let _ ← projectionRoot b refs src .lend
      let y ← locate b refs .write (.direct dst)
      unless y.type == .elementLoan l owner el false do throw "wrong loan element type"
      emit (.transfer src dst none)
      let moved ← relocate (← get).storage refs src dst none
      -- A nonoptional address is representable only when it is nonzero.
      return .assign y.base y.type.scalars (.fields [.slot x.base]) (← nextEdge pc moved)
    let .projected l root el true := x.type | throw "expected an optional projection"
    unless b.cfg.declarations[dst]? == some (.projected l root el false) do
      throw "wrong projection type"
    let base ← projectionRoot b refs src .lend
    emit (.transfer src dst none)
    let moved ← relocate (← get).storage refs src dst none
    let valid := Scalar.bin .and (.bin .ne (.slot x.base) (.num 0))
      (.bin .eq (.slot x.base) (.slot base))
    return .guard valid (← nextEdge pc moved)
  | .raw h src =>
    let x ← borrowAddress b refs h src .raw
    if x.view.holder.isNone || x.type.scalars.length != 1 then throw "invalid raw projection"
    emit (.seal h x.view x.base)
    return .jump (← nextEdge pc (install refs ⟨.raw h,h,x.base,1⟩))
  | .recover src dst =>
    unless (← register b src .raw) == (← register b dst .exclusive) do throw "invalid raw recovery"
    emit (.recover src dst)
    return .jump (← nextEdge pc (← relocate (← get).storage refs src dst none))
  | .transfer src dst =>
    unless (← register b src .exclusive) == (← register b dst .exclusive) do throw "invalid reference transfer"
    emit (.transfer src dst none)
    return .jump (← nextEdge pc (← relocate (← get).storage refs src dst none))

private def terminator (b : Body) (refs : Refs) (t : Terminator) : Decode Action := do
  match t with
  | .ret => finish b refs
  | .resume => finish b refs true
  | .unreachable => return .fault
  | .jump i => return .jump (← nextEdge ⟨i,0⟩ refs)
  | .allocArray ty count dest i =>
    let n ← operand b refs count
    let dst ← locate b refs .write dest
    let .dataPtr _ true _ := dst.type | throw "expected writable allocation destination"
    unless dst.type.valid do throw "invalid raw pointer layout"
    return .allocArray dst.base ty n (← nextEdge ⟨i,0⟩ refs)
  | .copyArray src dst count i =>
    let x ← locate b refs .read src
    let y ← locate b refs .read dst
    let .dataPtr _ _ ty := x.type | throw "expected raw copy source"
    let .dataPtr _ true out := y.type | throw "expected writable copy destination"
    unless x.type.valid && y.type.valid && ty == out do throw "invalid copy element type"
    let n ← operand b refs count
    return .copyArray ty (.slot x.base) (.slot y.base) n (← nextEdge ⟨i,0⟩ refs)
  | .freeArray ty ptr count i =>
    let p ← locate b refs .read ptr
    let .dataPtr _ true _ := p.type | throw "expected writable allocation base"
    unless p.type.valid do throw "invalid raw pointer layout"
    let n ← operand b refs count
    return .freeArray ty (.slot p.base) n (← nextEdge ⟨i,0⟩ refs)
  | .atomicLoad h dest i =>
    let x ← locate b refs .atomic (.indirect h)
    let .atomic layout k := x.type | throw "expected an atomic receiver"
    let y ← locate b refs .write dest
    unless y.type == .int layout k do throw "invalid atomic load type"
    return .assign y.base y.type.scalars (.fields [.slot x.base]) (← nextEdge ⟨i,0⟩ refs)
  | .atomicRmw op h value dest i =>
    let v ← operand b refs value
    let x ← locate b refs .atomic (.indirect h)
    let .atomic layout k := x.type | throw "expected an atomic receiver"
    let y ← locate b refs .write dest
    unless y.type == .int layout k && y.base != x.base do throw "invalid atomic update destination"
    return .rmw op x.base ⟨layout,k.signed,.integer⟩ v y.base (← nextEdge ⟨i,0⟩ refs)
  | .atomicStore h value i =>
    let v ← operand b refs value
    let x ← locate b refs .atomic (.indirect h)
    return .assign x.base x.type.scalars (.fields [v]) (← nextEdge ⟨i,0⟩ refs)
  | .newBox value dest i =>
    let z ← operand b refs value
    let dst ← locate b refs .write dest
    let .boxed _ _ false (some payload) := dst.type | throw "expected a box of a scalar"
    return .allocate dst.base payload z (← nextEdge ⟨i,0⟩ refs)
  | .destroy slot place i => bindDestroy b refs slot place i
  | .drop place i =>
    let storage := (← get).storage
    let x ← resolve b storage refs place
    let .boxed _ _ nullable payload := x.type | throw "unsupported destructor"
    unless ← beginDrop b refs place x do return .jump (← nextEdge ⟨i,0⟩ refs)
    if let some ty := payload then
      return .release nullable ty (.slot x.base) (← nextEdge ⟨i,0⟩ refs)
    -- An initialized None is the only trivial drop for opaque owners.
    return .guard (.bin .eq (.slot x.base) (.num 0)) (← nextEdge ⟨i,0⟩ refs)
  | .loadMember owner off field dest i =>
    if field.scalar?.any ScalarType.isAddress &&
        !b.cfg.ownerRead owner off field dest i then
      throw "an owned field must be taken or checked for drop"
    let src ← memberIndex b refs owner off field .read
    let dst ← locate b refs .write dest
    unless dst.type == field do throw "wrong destination type for box field"
    return .loadIndex dst.base src (← nextEdge ⟨i,0⟩ refs)
  | .assert test i => return .guard (← operand b refs test) (← nextEdge ⟨i,0⟩ refs)
  | .switch test cases other =>
    let value ← operand b refs test
    let storage := (← get).storage
    let edge := fun i => Edge.mk ⟨⟨i,0⟩,refs,storage⟩ []
    return .switch value (cases.map fun (v,i) => (v,edge i)) (edge other)
  | .call slot args dst i => bindCall b refs slot args dst i

private def instruction (b : Body) (c : Control) : Decode Action := do
  let some block := b.cfg.blocks[c.pc.block]? | throw s!"unknown basic block bb{c.pc.block}"
  if let some task := c.storage.pending then
    unless c.pc.statement == 0 do throw "invalid continuation after drop"
    if task.remaining.isEmpty then
      let some (.assign dst [.read (.move src)]) := block.statements.head?
        | throw "missing replacement move after drop"
      let old ← resolve b c.storage c.refs task.owner
      unless dst == task.owner && (← resolve b c.storage c.refs src).type == old.type do
        throw "incompatible reassignment after drop"
    else
      unless block.statements.isEmpty do throw "interrupted field destruction"
      match block.terminator with
      | .destroy .. | .drop .. => pure ()
      | _ => throw "missing field destructor"
  if c.pc.statement == block.statements.length then
    terminator b c.refs block.terminator
  else
    let some s := block.statements[c.pc.statement]? | throw "unknown statement"
    statement b c.pc c.refs s

def fetch (b : Body) (c : Control) : Except String (Action × Events) := do
  let (a, state) ← (instruction b c).run {storage := c.storage}
  return (a,state.events)

abbrev Transition := Option (Events × Machine)

def follow (es : Events) (i : Image) (f : Frame) (h : Radium.Heap) (k : Stack) (e : Edge)
    (next : Control → Registers := f.pointers i.body) : Transition :=
  some (es ++ e.events, ⟨.running i e.target f (next e.target) k,h⟩)

def chooseFields (xs : Fields) (indices : List Nat) : Option Fields := indices.mapM (xs[·]?)

def Index.resolve (src : Index) (f : Frame) (h : Radium.Heap) (xs : Fields) : Option Field := do
  let i ← evaluate h xs src.index
  let len ← evaluate h xs src.length
  guard (0 ≤ i ∧ i < len)
  let addr ← evaluate h xs src.slot.base
  let x ← (src.slot.path addr).project f.bases i
  guard (x.type = src.element)
  return x

def advance (image : Image) (f : Frame) (h : Radium.Heap) (k : Stack) (es : Events)
    (a : Action) (c : Control) (regs : Registers) (addresses : Fields) (next : Control → Registers) :
    Transition :=
  match a with
  | .fault => none
  | .ret xs => do
    let out ← operands h addresses xs
    return (es,⟨.returning (output image.body.cfg.signature regs out) k,h.close f.span⟩)
  | .jump e => follow es image f h k e next
  | .clear base width e => do
    let t ← clearFields h ((addresses.drop base).take width)
    follow es image f t k e next
  | .assign base types rhs e => do
    let r ← rhs.eval h addresses types
    let t ← storeFields h ((addresses.drop base).take types.length) r.data
    follow es image f t k e next
  | .rmw op base _ arg dest e => do
    let v ← evaluate h addresses arg
    let x ← addresses[base]?
    let (old,t) ← op.run x v h
    let u ← storeFields t ((addresses.drop dest).take 1) [old]
    follow es image f u k e next
  | .allocArray base ty count e => do
    let n ← evaluate h addresses count
    guard (0 < n ∧ n.toNat * ty.layout.size < 2^63)
    let (p,t) ← h.reserve .heap (ty.layout.physical.array n.toNat)
    let u ← storeFields t ((addresses.drop base).take 1) [Radium.Handle.observe p]
    follow es image f u k e next
  | .copyArray ty src dst count e => do
    let x ← evaluate h addresses src
    let y ← evaluate h addresses dst
    let n ← evaluate h addresses count
    guard (0 ≤ n ∧ n.toNat * ty.layout.size < 2^63)
    let t ← Radium.Region.copy h (Radium.Handle.location x) (Radium.Handle.location y)
      ty.layout.physical n.toNat
    follow es image f t k e next
  | .freeArray ty ptr count e => do
    let key ← evaluate h addresses ptr
    let n ← evaluate h addresses count
    let t ← h.free .heap (Radium.Handle.location key) (ty.layout.physical.array n.toNat)
    follow es image f t k e next
  | .allocate base ty value e => do
    let z ← evaluate h addresses value
    guard (ty.lo ≤ z ∧ z ≤ ty.hi)
    let (p,t) ← h.allocate .heap ty.layout.physical (ty.encode z)
    let u ← storeFields t ((addresses.drop base).take 1) [Radium.Handle.observe p]
    follow es image f u k e next
  | .release nullable ty owner e => do
    let key ← evaluate h addresses owner
    if nullable ∧ key = 0 then return ← follow es image f h k e next
    let t ← h.free .heap (Radium.Handle.location key) ty.layout.physical
    follow es image f t k e next
  | .formIndex dest ty base ix e => do
    let ptr ← evaluate h addresses base
    let i ← evaluate h addresses ix
    guard (0 ≤ i ∧ i < Int.ofNat (2^63 / ty.layout.size))
    let loc := (Radium.Handle.location ptr).offset ty.layout.physical i
    let _ ← Field.load ⟨loc,ty⟩ h
    let t ← storeFields h ((addresses.drop dest).take 1) [Radium.Handle.observe loc]
    follow es image f t k e next
  | .loadIndex base src e => do
    let field ← src.resolve f h addresses
    let v ← field.load h
    let t ← storeFields h ((addresses.drop base).take 1) [v]
    follow es image f t k e next
  | .storeIndex dst value e => do
    let field ← dst.resolve f h addresses
    let v ← evaluate h addresses value
    let t ← field.store h v
    follow es image f t k e next
  | .guard p e => do
    guard ((← evaluate h addresses p) = 1)
    follow es image f h k e next
  | .switch p cases other => do
    let key ← evaluate h addresses p
    let edge ← select key cases (some other)
    follow es image f h k edge next
  | .call slot args d => do
    let callee ← image.target slot
    let loaned ← chooseFields addresses d.loans
    let passed ← chooseFields f.bases d.bases
    let actual ← operands h addresses args
    return (es,← start callee h (loaned ++ passed) actual (⟨image,f,d,c.registers,regs,addresses⟩ :: k))

def step (m : Machine) : Transition :=
  match m.config with
  | .running image c f registers k => do
    let (a,es) ← (fetch image.body c).toOption
    let addresses ← f.addresses image.body m.heap es c.registers registers
    let source := {f with fields := addresses}
    advance image f m.heap k es a c registers addresses (source.carry image.body c.registers registers)
  | .returning _ [] => none
  | .returning r (saved :: k) => do
    let d := saved.delivery
    let source := {saved.frame with fields := saved.addresses}
    let (e,next) ← d.resume.deliver r (source.carry saved.caller.body saved.refs saved.registers)
    let h ← storeFields m.heap ((saved.addresses.drop d.dest).take d.result.length)
      (r.observation.data.take d.result.length)
    follow [] saved.caller saved.frame h k e next

def Step (m : Machine) (events : Events) (d : Machine) : Prop := step m = some (events,d)

theorem deterministic {c d d' : Machine} {es es' : Events} (h : Step c es d) (h' : Step c es' d') :
    es = es' ∧ d = d' :=
  Prod.mk.inj (Option.some.inj (h.symm.trans h'))

theorem marker_skip (b : Body) (p : Point) (refs : Refs) :
    statement b p refs .marker = statement b p refs .nop := rfl

end Svr.Semantics
