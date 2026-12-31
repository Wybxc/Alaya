import Svr.Logic.Typing.Interface

/-! The first fields in an activation are the actual lent regions.
Entry allocates private objects and writes only by-value arguments.
Retiring the frame leaves older bytes outside the lent footprint intact. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

structure Supplies (sg : Signature) (h : Radium.Heap) (loans : Fields) (s : Values) : Prop where
  ready : Ready h loans
  types : loans.map Field.type = sg.ownedTypes
  contents : loadFields h loans = some (sg.tail.map s.get)
  placed : Placed sg.owners loans

def Preserved (first : Nat) (xs : Fields) (h t : Radium.Heap) : Prop :=
  ∀ {r v}, Before first r → At h r v → (∀ x ∈ xs, x.region.Apart r) → At t r v

structure Entered (b : Body) (s : Values) (h : Radium.Heap) (loans : Fields)
    (f : Frame) (t : Radium.Heap) : Prop where
  holds : Holds b f t b.entry (gather s b.cfg.signature.order)
  borrowed : f.fields.take b.cfg.signature.ownedTypes.length = loans
  count : t.blocks.length = h.blocks.length + b.cfg.objects.length
  spent : t.high ≤ h.high + objectCost b.cfg.objects
  restore : (t.close f.span).active = h.active
  first : f.first = h.blocks.length
  width : f.span.count = b.cfg.objects.length
  privateFields : ∃ locals, f.fields = loans ++ locals ∧ Above f.first locals
  saved : Keeps h t []
  outside : ∀ {a}, Before f.first a → (∀ x ∈ loans, x.region.Apart a) →
    ∀ x ∈ f.fields, x.region.Apart a
  origins : ∀ x ∈ f.fields, x ∈ loans ∨ ∃ id ≥ f.first, x.loc.provenance = .alloc id
  frame : ∀ {u}, Preserved f.first f.fields t u → Keeps h u loans

variable {b : Body} {s : Values} {h t u : Radium.Heap} {loans xs ys : Fields} {first : Nat}

theorem Preserved.then_keeps (p : Preserved first xs t u) (k : Keeps h t xs) :
    Preserved first xs h u := fun old a apart => p old (k a apart) apart

theorem Above.apart (bound : Above first xs) {r : Radium.Region} (old : Before first r) :
    ∀ x ∈ xs, x.region.Apart r := by
  rintro x hx
  obtain ⟨i,lt,eq⟩ := old
  obtain ⟨j,ge,e⟩ := bound x hx
  left
  change x.loc.provenance ≠ r.loc.provenance
  rw [e,eq]
  simp; omega

theorem take_prefix {α : Type} (xs ys : List α) (n : Nat) :
    (xs ++ ys).take (xs.length + n) = xs ++ ys.take n := by
  simp [List.take_append,List.take_of_length_le (Nat.le_add_right xs.length n)]

theorem enterWith (bases : Fields) (ok : WellFormed b) (space : Room h (objectCost b.cfg.objects))
    (args : Supplies b.cfg.signature h loans s) (valid : fits s 0 b.cfg.signature.inputs) :
    ∃ f t, enterFrame b h (loans ++ bases) s = some (f,t) ∧
      f.bases = bases ∧ Entered b s h loans f t := by
  let sg := b.cfg.signature
  obtain ⟨locals,t,fresh,r⟩ := reserve ok.1 space
  have vtypes : (locals.take sg.valueTypes.length).map Field.type = sg.valueTypes := by
    rw [List.map_take,r.types,objects_eq]
    exact List.take_left
  have vsize : sg.valueTypes.length ≤ locals.length := by
    have eq := congrArg List.length vtypes
    simp only [List.length_map,List.length_take] at eq
    omega
  have loanlen : loans.length = sg.ownedTypes.length := by simpa using congrArg List.length args.types
  have sel := firstFields vsize
  have live := sel.ready r.ready List.nodup_range
  have byVal := ok.2.2.2.1
  have count : (sg.byValue.map s.get).length = (locals.take sg.valueTypes.length).length := by
    simp [Nat.min_eq_left vsize,← byVal.1,sg]
  obtain ⟨u,write,written,reads,kept,shape⟩ := storeFields_rule live count (vtypes.symm ▸ byVal.fits valid)
  have initialized := sel.restore r.ready written kept.onFields
  have apart := Above.disjoint r.above args.ready
  have old : Keeps h u locals := fun a dis => kept (r.keeps a (by simp))
    (fun y hy => dis y (sel.subset hy))
  have owner := Keeps.ready old apart args.ready
  have lent := (Keeps.loads old apart args.ready).trans args.contents
  have frame : Ready u (loans ++ locals) := ready_append.mpr ⟨owner,initialized,apart.symm⟩
  have len : (sg.order.map s.get).length = loans.length + sg.valueTypes.length := by
    simp only [Signature.order,List.length_map,List.length_append,loanlen]
    exact congr (congrArg Nat.add ok.2.2.1.1.symm) byVal.1.symm
  have init : Knows u (loans ++ locals) b.entry.storage.initialized (gather s sg.order) := by
    have read : loadFields u ((loans ++ locals).take (sg.order.map s.get).length) =
        some (sg.order.map s.get) := by
      rw [len,take_prefix,loadFields,List.mapM_append]
      change (do let a ← loadFields u loans
                 let v ← loadFields u (locals.take sg.valueTypes.length)
                 pure (a ++ v)) = _
      rw [lent,reads]
      simp [Signature.order,sg]
    have known := knows_prefix (by rw [len,List.length_append]; omega) read
    rw [len,loanlen] at known
    exact known
  let f : Frame := ⟨⟨h.blocks.length,b.cfg.objects.length⟩,loans ++ locals,bases⟩
  have pre : f.fields.take sg.ownedTypes.length = loans := by
    change (loans ++ locals).take _ = loans
    rw [← loanlen,List.take_left]
  have exterior {a} (prior : Before f.first a) (d : ∀ x ∈ loans, x.region.Apart a) :
      ∀ x ∈ f.fields, x.region.Apart a := by
    intro x mem
    rcases List.mem_append.mp mem with l | m
    · exact d x l
    · exact Above.apart r.above prior x m
  have unchanged : Keeps h u [] := fun a _ => old a (Above.apart r.above a.bound)
  refine ⟨f,u,by simp [enterFrame,fresh,write,f,sg,← loanlen],rfl,
    ⟨⟨?_,frame,init,?_,args.placed.append r.placed⟩,pre,?_,?_,?_,rfl,rfl,⟨locals,rfl,r.above⟩,unchanged,exterior,?_,?_⟩⟩
  · change (loans ++ locals).map Field.type = _
    rw [List.map_append,args.types,r.types]
    rfl
  · rw [show f.fields.take b.cfg.signature.ownedTypes.length = loans from pre]
    intro x mem
    obtain ⟨_,_,a⟩ := args.ready.valid x mem
    exact a.bound
  · exact (shape_length shape).trans r.count
  · rw [shape_high shape]; exact r.spent
  · exact (Radium.Heap.close_congr (shape_active shape) _).trans r.restore
  · intro x hx
    exact (List.mem_append.mp hx).imp_right (r.above x)
  · intro final preserve region bytes a dis
    exact preserve a.bound (unchanged a (by simp)) (exterior a.bound dis)

theorem enter (ok : WellFormed b) (space : Room h (objectCost b.cfg.objects))
    (args : Supplies b.cfg.signature h loans s) (valid : fits s 0 b.cfg.signature.inputs) :
    ∃ f t, enterFrame b h loans s = some (f,t) ∧ Entered b s h loans f t := by
  obtain ⟨f,t,entry,_,ready⟩ := enterWith [] ok space args valid
  exact ⟨f,t,by simpa using entry,ready⟩

theorem prepare {image : Image} {n : Nat} (ok : WellFormed image.body)
    (enough : Room .empty (objectCost image.body.cfg.signature.owners + n))
    (valid : fits s 0 image.body.cfg.signature.inputs) (arity : s.data.length = image.body.cfg.signature.inputs.length) :
    ∃ o, ownInputs image.body.cfg.signature s = some o ∧
      Supplies image.body.cfg.signature o.heap o.fields s ∧ Room o.heap n := by
  let sg := image.body.cfg.signature
  obtain ⟨xs,h,a,r⟩ := reserve ok.2.1 (Room.mono enough (Nat.le_add_right ..))
  have count : (sg.tail.map s.get).length = xs.length := by
    have eq := congrArg List.length r.types
    simp only [List.length_map] at eq ⊢
    exact (eq.trans ok.2.2.1.1).symm
  obtain ⟨t,w,ready,read,_,shape⟩ := storeFields_rule r.ready count
    (by rw [r.types]; exact ok.2.2.1.fits valid)
  refine ⟨⟨xs,t⟩,by simp [ownInputs,a,w,sg,guard,arity],⟨ready,r.types,read,r.placed⟩,?_⟩
  exact Room.after enough (by rw [shape_high shape]; exact r.spent)

end Svr.Logic.Memory
