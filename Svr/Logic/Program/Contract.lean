import Svr.Logic.Program.Provides

/-! Opening a pure call allocates a fresh arena, and opening an owned
call changes the caller's existing entry. No bytes are reconstructed on
return. The framed and pure client interfaces specialize the same Noel `twp`. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Spec
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

def Compatible (h : Env) (p : Port) : Prop :=
  p.retains = true → h.lookup p.key.allocation = some p.before

variable [model : Model] {E : CoPset} {Q : Values → SpatialProp}
  {image : Svr.Semantics.Image} {api : PublicSpec} {s : Values}

private theorem launch {m : Svr.Semantics.Machine} (key : Allocation)
    (ready : image.launch s = some m)
    (next : ∀ id, ((port key image s).retains = true → id = key.allocation) →
      let a := (port key image s).arena id
      own a.key (a.active m.heap) ⊢ₙ twp world E (.active a m.config) Q) :
    pre (port key image s) ⊢ₙ twp world E (.begin key image s) Q := by
  refine instruction (fun env => Compatible env (port key image s)) rfl ?_ ?_ ?_
  · intro env
    unfold pre
    split
    · exact Complete.trans (Heap.lookup heapName env _ _ _) (BI.pure_mono fun eq _ => eq)
    · exact BI.pure_intro (fun h => by contradiction)
  · intro env ok
    cases keep : (port key image s).retains with
    | false =>
      obtain ⟨id,fresh⟩ := Heap.Map.fresh env
      exact ⟨_,_,_,Physical.beginPure keep ready fresh⟩
    | true => exact ⟨_,_,_,Physical.beginOwned keep ready (ok keep)⟩
  · intro env ok t env' fs move
    cases move with
    | @beginPure _ _ _ u _ id privateEntry actual fresh =>
      cases Option.some.inj (ready.symm.trans actual)
      refine ⟨rfl,?_⟩
      simp only [pre,privateEntry,Bool.false_eq_true,↓reduceIte,BI.sep_emp.to_eq]
      let a := (port key image s).arena id
      refine Complete.trans (Heap.alloc heapName fresh (a.active m.heap))
        (Complete.trans (basic_to_shift (E := E)) ?_)
      exact MaskedUpdate.mono (BI.sep_mono_right (next id (by simp [privateEntry])))
    | beginOwned keep actual seen =>
      cases Option.some.inj (ready.symm.trans actual)
      refine ⟨rfl,?_⟩
      simp only [pre,keep,↓reduceIte]
      let a := (port key image s).arena key.allocation
      refine Complete.trans (Heap.store heapName seen (a.active m.heap))
        (Complete.trans (basic_to_shift (E := E)) ?_)
      exact MaskedUpdate.mono (BI.sep_mono_right (next key.allocation (fun _ => rfl)))

private theorem finish (p : Port) (id : Nat) (r : Values) (h : Svr.Semantics.Radium.Heap)
    (same : p.retains = true → id = p.key.allocation)
    (result : Svr.Logic.Memory.Retained p.signature p.owners.fields h r) :
    own (p.arena id).key ((p.arena id).active h) ⊢ₙ
      twp world E (.active (p.arena id) (.returning r []))
        (fun v => Connectives.pure (v = r) ∗ₙ post p v) := by
  let a := p.arena id
  refine twp_primitive world (fun env => env.lookup a.key.allocation = some (a.active h))
    rfl (fun env => Heap.lookup heapName env _ _ _) ?_ ?_
  · intro env ok
    exact ⟨_,_,_,Physical.finish ok⟩
  · intro env ok t env' fs move
    cases move with
    | compute _ step => contradiction
    | finish seen =>
      cases Option.some.inj (ok.symm.trans seen)
      refine ⟨r,rfl,rfl,?_⟩
      cases keep : p.retains with
      | false =>
        simp only [post,keep,Bool.false_eq_true,↓reduceIte]
        refine Complete.trans (Heap.free heapName ok) (Complete.trans (basic_to_shift (E := E)) ?_)
        have free : (p.arena id).finish r h = none := by simp [Arena.finish,Port.arena,keep]
        rw [free]
        exact MaskedUpdate.mono (Complete.trans BI.sep_emp.mpr
          (BI.sep_mono_right (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl)))))
      | true =>
        have eq := same keep
        subst id
        let final : Owner :=
          ⟨p.key.generation,p.owners.fields,h,pending p.signature.returnsRef r⟩
        have stored : (p.arena p.key.allocation).finish r h = some final := by
          simp [Arena.finish,Port.arena,keep,final]
        rw [stored]
        refine Complete.trans (Heap.store heapName ok final) (Complete.trans (basic_to_shift (E := E)) ?_)
        refine MaskedUpdate.mono (BI.sep_mono_right (Complete.trans BI.emp_sep.mpr
          (BI.sep_mono (BI.pure_intro rfl) ?_)))
        simp only [post,keep,↓reduceIte,contents]
        refine Complete.trans ?_ (BI.exists_intro h)
        exact Complete.trans BI.emp_sep.mpr (BI.sep_mono_left
          (BI.pure_intro ⟨result.ready,result.types,result.contents⟩))

def Pre (key : Allocation) (i : Svr.Semantics.Image) (spec : PublicSpec) (x : Values) : SpatialProp :=
  Connectives.pure (spec.contract.pre x) ∗ₙ pre (port key i x)

def Post (key : Allocation) (i : Svr.Semantics.Image) (spec : PublicSpec) (x r : Values) : SpatialProp :=
  Connectives.pure (Execution i x r ∧ spec.contract.post x r) ∗ₙ post (port key i x) r

theorem verified (p : Provides image api) (key : Allocation) (x : Values) :
    Pre key image api x ⊢ₙ twp world E (.begin key image x) (Post key image api x) := by
  refine BI.pure_elim (api.contract.pre x)
    (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp) fun input => ?_
  obtain ⟨owners,startup,supplies,space⟩ := Svr.Logic.Memory.prepare p.checked p.enough
    (s := x) (by rw [p.signature]; exact input.1) (by rw [p.signature]; exact input.2.1)
  obtain ⟨loans,m,checked,initial,entry,rule⟩ :=
    p.invoke x input owners.heap owners.fields [] [] supplies space
  have start : image.launch x = some m := by simp [Svr.Semantics.Image.launch,startup,entry]
  unfold Pre
  rw [(BI.pure_emp input).to_eq, BI.emp_sep.to_eq]
  refine launch key start ?_
  intro id same
  let a := (port key image x).arena id
  refine Complete.trans BI.emp_sep.mpr ?_
  refine before (Complete.trans (BI.sep_mono_left (acquireAccount initial loans []))
    (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm))) ?_
  refine rule.prove a E _ ?_
  rintro ⟨cfg,h⟩ gs ⟨r,eq,saved,result,ok⟩ trace
  change cfg = _ at eq
  subst cfg gs
  have done : Execution image x r := ⟨initial,loans,m,h,checked,start,trace⟩
  have retained : Svr.Logic.Memory.Retained (port key image x).signature
      (port key image x).owners.fields h r := by
    simpa [Svr.Semantics.Boundary.port,startup] using result.retained
  rw [owns,ownedAccounts,BI.sep_emp.to_eq]
  refine Complete.trans (finish (port key image x) id r h same retained) (mono ?_)
  intro v
  exact BI.sep_mono_left (BI.pure_mono fun eq => eq.symm ▸ And.intro done ok)

def Framed (i : Svr.Semantics.Image) (spec : PublicSpec) : Prop :=
  ∀ (key : Allocation) (x : Values) (F : SpatialProp) (E : CoPset),
    Pre key i spec x ∗ₙ F ⊢ₙ twp world E (.begin key i x) (fun r => Post key i spec x r ∗ₙ F)

theorem framed (provider : Provides image api) : Framed image api :=
  fun key x F _ => Complete.trans (BI.sep_mono_left (verified provider key x)) (twp_frame world F)

theorem pureFrame (provider : Provides image api) (pureABI : image.body.cfg.signature.roots = [])
    (key : Allocation) (x : Values) (input : api.contract.pre x) (F : SpatialProp) :
    F ⊢ₙ twp world E (.begin key image x)
      (fun r => Connectives.pure (api.contract.post x r) ∗ₙ F) := by
  have h := framed provider key x F E
  have pureCall : (port key image x).retains = false := by simp [Port.retains,Svr.Semantics.Boundary.port,pureABI]
  simp only [Pre, Post, pre,post,pureCall,Bool.false_eq_true, ↓reduceIte,
    (BI.pure_emp input).to_eq, BI.emp_sep.to_eq, BI.sep_emp.to_eq] at h
  exact Complete.trans h (mono fun _ => BI.sep_mono_left (BI.pure_mono And.right))

end Svr.Logic.Spatial
