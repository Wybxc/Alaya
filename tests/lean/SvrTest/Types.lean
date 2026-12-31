import Svr.Logic.Places
import Svr.Logic.Program.Access
import Svr.Logic.Program.Assertion
import Svr.Logic.Typing.Function
import Alaya.Language.Audit

namespace SvrTest.Types
open Svr.Rust Svr.Semantics Svr.Logic Svr.Logic.Spatial LifetimeLogic Noel
open scoped Noel.Logic

private def byte : ScalarType := ⟨⟨1,1⟩,false,.integer⟩
private def two := Span.mk 0 2
private def m : Storage := {vacant := [], initialized := [0,1]}
private def first : Permissions := [⟨.loan 0,none,4,⟨0,1⟩,⟨0,1⟩,true,false⟩]

#guard LocationType.initialization m two == .full
#guard LocationType.initialization (m.taken 0 1) two == .partial
#guard LocationType.initialization (m.taken 0 2) two == .empty
#guard LocationType.initialization ((m.taken 1 1).written 2 1 1) two == .full
#guard LocationType.rights first ⟨none,0⟩ two == .suspended
#guard LocationType.rights first ⟨none,1⟩ ⟨1,1⟩ == .exclusive
#guard LocationType.rights first ⟨some 4,0⟩ ⟨0,1⟩ == .exclusive
#guard LocationType.rights (first.map fun p => {p with ready := false}) ⟨none,0⟩ two == .readOnly

-- The external vector carries allocation identity, while the actual
-- field occupies one machine word of pointer fragments.
private def pointer := ScalarType.address true
private def address : HeapAddress := ⟨12,4096,by decide,by decide,by decide⟩
#guard (pointer.encode address.key).length == 8
#guard pointer.decode (pointer.encode address.key) == some address.key
#guard pointer.decode (pointer.encode 0) == some 0
#guard (ScalarType.address false).decode (pointer.encode 0) == none
#guard pointer.decode (Radium.IntType.usize.encode 4096) == none
#guard Radium.decodeInt .usize (pointer.encode address.key) == none
#guard pointer.decode ((pointer.encode address.key).set 1 .poison) == none

private def reuseAddress : Option Bool := do
  let layout : Radium.Layout := ⟨8,3⟩
  let (first,h) ← Radium.Heap.empty.reserve .heap layout
  let f : Field := ⟨first,pointer⟩
  let key := Radium.Handle.observe first
  let h ← f.store h key
  guard ((← f.load h) = key)
  let t ← h.free .heap first layout
  let (second,u) ← t.reserve .heap layout
  let g : Field := ⟨second,pointer⟩
  let other := Radium.Handle.observe second
  let u ← g.store u other
  return first.addr == second.addr && key != other && f.load u == none &&
    g.load u == some other && (u.free .heap first layout).isNone

#guard reuseAddress == some true

variable [Model]

private def pair : SemanticType SpatialProp :=
  (SemanticType.scalar byte).product SemanticType.boolean

example : pair.Copy := (SemanticType.copy_plain _).product (SemanticType.copy_plain _)

example : (pair.array 5).Copy :=
  ((SemanticType.copy_plain _).product (SemanticType.copy_plain _)).array _

-- An affine BI permits weakening but this type still requires a destructor.
private def guarded : SemanticType SpatialProp := {pair with needsDrop := fun _ => True}

example : ¬guarded.TrivialDrop := by
  intro drop
  exact drop.noDestructor ((⟨0,by decide⟩ : SemanticType.Bounded byte),false) trivial

example (f : Field) (a : SemanticType.Bounded f.type) :
    (TypedPlace.scalar resources f).owns a = Memory.field resources f a.val :=
  TypedPlace.scalar_owns f a

private def payloadType := RustType.int ⟨1,1⟩ .u8
private def item : SemanticType SpatialProp := SemanticType.scalar byte
example : ¬ (item.optionalBox payloadType rfl).TrivialDrop :=
  item.box_needs_drop payloadType rfl address ⟨0,by decide⟩

run_meta Alaya.Language.audit [``SemanticType.box_distinct,``SemanticType.option_some,
  ``SemanticType.box_needs_drop,``Radium.Handle.injective,``Radium.Handle.roundtrip,
  ``HeapAddress.location,``Memory.roundtrip,``TypedRvalue.value,``TypedStatement.preserve,
  ``TypedBlock.execute,``TypedBlock.append,``TypedBlock.stmt,``Executes.block,
  ``TypedFunction.weaken,``TypedFunction.frame,``TypedFunction.consequence,
  ``TypedValue.append,``SemanticType.Copy.product,
  ``TypedPlace.reborrowLeft,``TypedPlace.reborrowRight,``TypedPlace.closeLeft,
  ``TypedPlace.product_owns,``TypedPlace.cell_eq,``TypedPlace.copy,``TypedPlace.focus,
  ``observeTyped,``writeTyped,``LocationType.moved,``LocationType.sibling,
  ``LocationType.hole,``LocationType.putBack,``LocationType.exclusive,``LocationType.check_iff]
end SvrTest.Types
