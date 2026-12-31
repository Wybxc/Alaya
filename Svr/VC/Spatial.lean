import Svr.VC.Procedure
import Svr.Logic.Program.Box
import Svr.Logic.Program.Copy

/-! Spatial premises for the same inspected rows as the scalar automation.
They are ordinary BI assertions. A successor can be a proved suffix or
an obligation at a cut. No assertion is evaluated as Rust code. -/
namespace Svr.VC.Resource
open Svr.Semantics Svr.Rust Svr.Logic Svr.Logic.Spatial Svr.Spec LifetimeLogic Noel
open scoped Noel.Logic

abbrev Back (A : Type) := Site → Values → A
structure Demand where
  effect : HeapEffect
  run : (A : Type) → BI A → Cells A → (Values → A) → Back A → Values → A

/-- A straight-line step passes its successor's bound through unchanged.
Recomputing a maximum and an optional history at every assignment forces
the kernel to normalize the entire suffix at each call. -/
def alternatives (ds : List Demand) :=
  match ds with
  | [d] => d.effect
  | _ => (ds.map Demand.effect).foldr HeapEffect.join .empty

private theorem alternatives_fold (ds : List Demand) :
    alternatives ds = (ds.map Demand.effect).foldr HeapEffect.join .empty := by
  match ds with
  | [] | _ :: _ :: _ => rfl
  | [d] =>
    change d.effect = d.effect.join .empty
    exact (HeapEffect.join_empty _).symm

private theorem alternatives_cons (d : Demand) (ds : List Demand) :
    alternatives (d :: ds) = d.effect.join (alternatives ds) := by
  rw [alternatives_fold,alternatives_fold]
  rfl

def charge (cap : Nat) (slots : List HeapEffect) (remaining : HeapEffect) : Action → HeapEffect
  | .allocArray _ ty .. => remaining.spend (bufferCost ty cap)
  | .freeArray .. => remaining.spend 0
  | .allocate _ ty .. => remaining.spend (Radium.Heap.LayoutCost ty.layout.physical)
  | .release .. => remaining.spend 0
  | .call k .. => (slots[k]?.getD .stable).sequence remaining
  | _ => remaining

/-- A linked provider may leave an arbitrarily long history of retired
stack identities. Reusing its address space is safe, assuming a fresh
finite identity for another allocation requires additional evidence. -/
def compatible (slots : List HeapEffect) (remaining : HeapEffect) : Action → Bool
  | .call k .. => (slots[k]?.getD .stable).permits remaining
  | _ => true

section
variable {A : Type} [b : BI A]

def require (φ : Prop) (P : A) := Alaya.BI.emptyFact b φ ∗ₙ P

def allocateBuffer (cell : Cells A) (ty : ScalarType) (n : Int) (k : Int → A) :=
  Alaya.BI.saved b (freshBuffer b cell ty n) k

structure Transfer where
  fromCap : Int
  toCap : Int
  values : List Int

def copyBuffer (cell : Cells A) (ty : ScalarType) (src dst n : Int) (next : A) :=
  Alaya.BI.existsOf b fun r : Transfer =>
    require (n = r.values.length ∧ n ≤ r.toCap) <|
      cell (.array ty []) dst r.toCap ∗ₙ cell (.array ty r.values) src r.fromCap ∗ₙ
        ((cell (.array ty r.values) dst r.toCap ∗ₙ cell (.array ty r.values) src r.fromCap)
          -∗ₙ next)

def releaseBuffer (cell : Cells A) (ty : ScalarType) (key n : Int) (next : A) :=
  Alaya.BI.existsOf b fun xs => cell (.array ty xs) key n ∗ₙ next

def create (cell : Cells A) (ty : ScalarType) (z : Int) (k : Int → A) :=
  Alaya.BI.saved b (offered b cell ty z) k

def dispose (cell : Cells A) (ty : ScalarType) (key : Int) (next : A) :=
  Alaya.BI.existsOf b fun z => blockCells b cell ty key z ∗ₙ next

def read (cell : Int → A) (ty : ScalarType) (next : Int → A) :=
  Alaya.BI.existsOf b fun v =>
    cell v ∗ₙ (cell v -∗ₙ (Connectives.pure (ty.lo ≤ v ∧ v ≤ ty.hi) →ₙ next v))

def write (cell : Int → A) (z : Int) (next : A) :=
  Alaya.BI.existsOf b fun v => cell v ∗ₙ (cell z -∗ₙ next)

structure ReadRange where
  base : Int
  capacity : Int
  before : List Int
  value : Int
  tail : List Int
  keep : Bool

structure WriteRange where
  base : Int
  capacity : Int
  before : List Int
  tail : List Int

def borrowBuffer (cell : Cells A) (ty : ScalarType) (key i : Int) (next : Int → A) :=
  Alaya.BI.existsOf b fun cap : Int =>
    Alaya.BI.existsOf b fun xs : List Int =>
      let addr := key + i * ty.layout.size
      require (i < (xs.length : Int)) <|
        cell (.array ty xs) key cap ∗ₙ (cell (.array ty xs) key cap -∗ₙ
          (Connectives.pure ((ScalarType.address false).lo ≤ addr ∧
            addr ≤ (ScalarType.address false).hi) →ₙ next addr))

/-- A raw address can be justified by a single cell or by a whole
allocation. Both alternatives must explain the same physical index. -/
def rawRead (cell : Cells A) (key i : Int) (ty : ScalarType) (next : Int → A) :=
  Alaya.BI.existsOf b fun choice : Option ReadRange =>
    match choice with
    | none => read (cell (.buffer key ty) i) ty next
    | some r => require (AtIndex ty r.base key i r.before.length) <|
      cell (.array ty (r.before ++ r.value :: r.tail)) r.base r.capacity ∗ₙ
        (cell (.array ty (retainedPrefix r.keep r.before r.value r.tail)) r.base r.capacity -∗ₙ
          (Connectives.pure (ty.lo ≤ r.value ∧ r.value ≤ ty.hi) →ₙ next r.value))

def rawWrite (cell : Cells A) (key i : Int) (ty : ScalarType) (z : Int) (next : A) :=
  Alaya.BI.existsOf b fun choice : Option WriteRange =>
    match choice with
    | none => write (cell (.buffer key ty) i) z next
    | some r => require (AtIndex ty r.base key i r.before.length ∧ (r.before.length : Int) < r.capacity) <|
      cell (.array ty (r.before ++ r.tail)) r.base r.capacity ∗ₙ
        (cell (.array ty (r.before ++ z :: r.tail.tail)) r.base r.capacity -∗ₙ next)

def through (path : CellPath) (plain : A) (raw : Int → A) : A :=
  match path with
  | .buffer key _ => raw key
  | _ => plain

/-- A local mathematical claim has to hold at this instruction's actual
snapshot. Peeling the resulting pure facts leaves the action unchanged. -/
def atPoint (s : Values) (next : A) : Steps → A
  | [] => next
  | .proved p .. :: more | .math _ (some p) :: more =>
    require (p.eval s = 1) (atPoint s next more)
  | .spatial p :: more =>
    require (p.formula.holds s) (Connectives.pure (p.formula.holds s) →ₙ atPoint s next more)
  | .via p q _ :: more =>
    require (Checkpoint.Entails p.formula q ∧ p.formula.holds s)
      (Connectives.pure (q.holds s) →ₙ atPoint s next more)
  | _ :: more => atPoint s next more

def first : List (Values → A) → Values → A
  | [] => fun _ => Connectives.pure False
  | k :: _ => k

def select (key : Int) : List Int → List (Values → A) → Values → A
  | [], ds => first ds
  | _ :: _, [] => fun _ => Connectives.pure False
  | v :: vs, d :: ds => fun s => if key = v then d s else select key vs ds s

def action (cap : Nat) (mode : Correctness) (slots : List Procedure) (sig : Svr.Rust.Signature) (size : Nat) (cell : Cells A) (K : Values → A) (ds : List (Values → A)) (s : Values) :
    Action → A
  | .ret xs => require (Observed sig (values s xs)) (K (values s xs))
  | .fault => Connectives.pure False
  | .call k args d =>
    match slots[k]?, d.resume with
    | some p, .direct _ =>
      if Memory.Selects sig.slices d.bases p.signature.slices ∧
          args.length = p.signature.inputs.length ∧ p.mode.covers mode then
        let input := values s args
        require (fits input 0 p.signature.inputs) <|
          invoke b p (projectCells b cell d.bases) input fun r =>
            first ds (resumed size s d p.signature.resultWidth (vector p.signature r))
      else Connectives.pure False
    | _, _ => Connectives.pure False
  | .jump _ | .clear .. => first ds s
  | .rmw op base ty arg dest _ =>
    require (rmwSafe ty (s base) (arg.eval s)) (first ds (rmwState size s op base ty arg dest))
  | .assign base ts rhs _ =>
    let r := values s (exactFields rhs)
    require (fits r 0 ts) (first ds (patch size s (List.range' base ts.length) r.data))
  | .guard test _ => require (test.eval s = 1) (first ds s)
  | .switch test cases _ => select (test.eval s) (cases.map Prod.fst) ds s
  | .allocArray dst ty count _ =>
    let n := count.eval s
    require (0 < n ∧ n.toNat * ty.layout.size ≤ bufferLimit ty cap) <|
      allocateBuffer cell ty n fun key => first ds (patch size s (List.range' dst 1) [key])
  | .copyArray ty src dst count _ =>
    copyBuffer cell ty (src.eval s) (dst.eval s) (count.eval s) (first ds s)
  | .freeArray ty ptr count _ =>
    releaseBuffer cell ty (ptr.eval s) (count.eval s) (first ds s)
  | .allocate dst ty value _ =>
    let z := value.eval s
    require (ty.lo ≤ z ∧ z ≤ ty.hi) <|
      create cell ty z fun key => first ds (patch size s (List.range' dst 1) [key])
  | .release nullable ty value _ =>
    let key := value.eval s
    let drop := require (0 < key) (dispose cell ty key (first ds s))
    if nullable then (if key = 0 then first ds s else drop) else drop
  | .formIndex dst ty base index _ =>
    let j := index.eval s
    require (0 ≤ j ∧ j < Int.ofNat (2^63 / ty.layout.size)) <|
      borrowBuffer cell ty (base.eval s) j fun addr => first ds (patch size s (List.range' dst 1) [addr])
  | .loadIndex dst src _ =>
    let j := src.index.eval s
    require (0 ≤ j ∧ j < src.length.eval s) <|
      let next := fun v => first ds (patch size s (List.range' dst 1) [v])
      through (src.path s) (read (cell (src.path s) j) src.element next)
        (fun key => rawRead cell key j src.element next)
  | .storeIndex dst value _ =>
    let j := dst.index.eval s
    let z := value.eval s
    require (0 ≤ j ∧ j < dst.length.eval s) <|
      require (dst.element.lo ≤ z ∧ z ≤ dst.element.hi) <|
        through (dst.path s) (write (cell (dst.path s) j) z (first ds s))
          (fun key => rawWrite cell key j dst.element z (first ds s))

end

def condition (cap : Nat) (mode : Correctness) (slots : List Procedure) (sig : Svr.Rust.Signature) (size : Nat)
    (a : Action) (ds : List Demand) (steps : Steps) : Demand :=
  ⟨charge cap (slots.map Procedure.effect) (alternatives ds) a,fun A b cell K back s =>
    letI := b
    atPoint s (action cap mode slots sig size cell K (ds.map (fun d => d.run A b cell K back)) s a) steps⟩

def cut (u : OpenSource) (site : Site) : Demand := ⟨u.restart,fun _ _ _ _ back => back site⟩

def At [Model] (scope : Scope) (u : OpenSource) (i : Image) (xs : Fields) (K : Values → SpatialProp)
    (site : Site) (need : Values → SpatialProp) (fee : HeapEffect) : Prop :=
  ∀ s, Executes u.loans i site.control site.live xs s (need s) K scope fee

/-- A checked row has to take a step before it can use a cut. Only
a successor can transfer control directly to a cut. -/
def Derives (depth : Scope → Scope) (u : OpenSource) (site : Site) (d : Demand) : Prop :=
  ∀ i : Image, i.body = u.body → Link.Supplied Implements i u.slots →
    ∀ [_m : Model] (xs : Fields) K (back : Back SpatialProp) (scope : Scope),
    scope ≤ .full u.mode → (∀ target, At (depth scope) u i xs K target (back target) u.restart) →
    At scope u i xs K site (d.run SpatialProp inferInstance (cells xs) K back) d.effect

abbrev Proves := Derives Scope.prior
abbrev Successor := Derives id

theorem Proves.cut (u : OpenSource) (site : Site) : Successor u site (Resource.cut u site) :=
  fun _ _ _ [_] _ _ _ _ _ ih => ih site

theorem Proves.next {u site d} (proof : Proves u site d) : Successor u site d :=
  fun i code bound [_] xs K back scope ok ih => proof i code bound xs K back scope ok
    fun target s => (ih target s).restrict scope.earlier

inductive Successors (u : OpenSource) (ps : Permissions) : List Edge → List Demand → Prop where
  | nil : Successors u ps [] []
  | cons {e es next d ds} :
      arrive u.loans ps e = .ok next → Successor u next d → Successors u ps es ds →
      Successors u ps (e :: es) (d :: ds)

section
variable [m : Model] {scope : Scope} {fee : HeapEffect} {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s : Values} {xs : Fields} {P : SpatialProp} {K : Values → SpatialProp}
  {ds : List (Values → SpatialProp)}

theorem learn {φ : Prop} (run : φ → Executes loans i c ps xs s P K scope fee) :
    Executes loans i c ps xs s (require φ P) K scope fee := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ stage member kont
  refine Complete.trans (BI.sep_mono_right BI.sep_assoc.mp) (Complete.trans BI.sep_left_comm.mp ?_)
  exact Alaya.BI.emptyElim inferInstance φ _ _ fun fact =>
    run fact f h k gs hold roots types room limit saved stack extra E Φ stage member kont

/-- Recover the selected fields from the current private frame, use the
submitted BI rule, then return exactly those fields before continuing.
An arbitrary user assertion and any caller's frame remain untouched. -/
theorem fieldAt {p : Checkpoint} {q : SpatialFormula} (fit : p.Fits i.body c)
    (balanced : q.balanced = true) (same : p.formula.keys.Perm q.keys)
    (rule : Checkpoint.Entails p.formula q) (ok : p.formula.holds s)
    (next : Executes loans i c ps xs s P K scope fee) :
    Executes loans i c ps xs s (Connectives.pure (q.holds s) →ₙ P) K scope fee := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ stage member kont
  have free : Memory.External (outside limit h) f.fields := by
    intro a ha
    exact ha.2.smaller stack.visible
  obtain ⟨expose,collect⟩ := Checkpoint.access fit ok hold free start.config accounts m
  refine before (Complete.trans (BI.sep_mono_left expose) BasicUpdate.frame_right) ?_
  refine Checkpoint.localRule (View.atSlot (f.fields[·]?)) s fit.1 balanced same rule fun _ fact => ?_
  refine before (Complete.trans (BI.sep_mono_left collect) BasicUpdate.frame_right) ?_
  have drop : (Connectives.pure (q.holds s) →ₙ P) ⊢ₙ P :=
    Complete.trans (BI.and_intro Complete.refl (BI.pure_intro fact)) (BI.imp_elim Complete.refl)
  exact Complete.trans (BI.sep_mono_right (BI.sep_mono_left drop))
    (next f h k gs hold roots types room limit saved stack extra E Φ stage member kont)

theorem atPoint_sound {steps : Steps} (valid : Supported i.body c steps)
    (run : Executes loans i c ps xs s P K scope fee) :
    Executes loans i c ps xs s (atPoint s P steps) K scope fee := by
  induction steps with
  | nil => exact run
  | cons step more ih =>
    have tail := ih (fun a h => valid a (.tail _ h))
    have here := valid step (.head _)
    cases step with
    | math _ cut => cases cut with
      | none => exact tail
      | some p => exact learn fun _ => tail
    | proved _ _ _ _ _ => exact learn fun _ => tail
    | checkpoint _ _ => exact tail
    | spatial p =>
      have fit : p.Fits i.body c := here
      exact learn fun h => fieldAt fit fit.1 (.refl _) (.refl _) h tail
    | via p q a =>
      have fit : Step.Fits i.body c (.via p q a) := here
      exact learn fun h => fieldAt fit.1 fit.2.1 fit.2.2 h.1 h.2 tail

theorem choose {X : Type} {F : X → SpatialProp}
    (run : ∀ v, Executes loans i c ps xs s (F v) K scope fee) :
    Executes loans i c ps xs s (Alaya.BI.existsOf inferInstance F) K scope fee := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ stage member kont
  refine Complete.trans (BI.sep_mono_right BI.sep_exists_right.mp) ?_
  exact Complete.trans BI.sep_exists_left.mp (BI.exists_elim fun v =>
    run v f h k gs hold roots types room limit saved stack extra E Φ stage member kont)

theorem impossible : Executes loans i c ps xs s (Connectives.pure False) K scope fee := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ stage member kont
  exact BI.pure_elim False (Complete.trans
    (BI.sep_mono BIAffine.drop (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp))
    BI.emp_sep.mp)
    False.elim

inductive Paths (fee : HeapEffect) (scope : Scope) (loans : Schedule) (i : Image) (ps : Permissions) (xs : Fields)
    (K : Values → SpatialProp) : List Edge → List (Values → SpatialProp) → Prop where
  | nil : Paths fee scope loans i ps xs K [] []
  | cons {e es d ds} :
      (∀ s, Continues loans i ps e xs s (d s) K scope fee) →
      Paths fee scope loans i ps xs K es ds → Paths fee scope loans i ps xs K (e :: es) (d :: ds)

theorem paths {u : OpenSource} {es alternatives}
    (ready : Successors u ps es alternatives) (code : i.body = u.body)
    (bound : Link.Supplied Implements i u.slots) {back : Back SpatialProp} (le : scope ≤ Scope.full u.mode)
    (ih : ∀ site, At scope.prior u i xs K site (back site) u.restart)
    (budget : fee.covers (Resource.alternatives alternatives)) :
    Paths fee scope u.loans i ps xs K es
      (alternatives.map (fun d => d.run SpatialProp inferInstance (cells xs) K back)) := by
  induction ready with
  | nil => exact .nil
  | cons arrival proof _ tail =>
    obtain ⟨equal,perm⟩ := arrive_sound arrival
    rw [alternatives_cons] at budget
    have left := budget.trans (HeapEffect.join_left _ _)
    have right := budget.trans (HeapEffect.join_right _ _)
    refine .cons (fun s => ⟨_,perm,?_⟩) (tail right)
    rw [equal]
    exact (proof i code bound xs K back scope.prior (Scope.trans scope.earlier le) ih s).weaken left

private theorem direct {e : Edge} (r : Paths fee scope loans i ps xs K [e] ds) (s : Values) :
    Continues loans i ps e xs s (first ds s) K scope fee := by
  cases r with
  | cons go _ => exact go s

private theorem selected {key : Int} {cases : List (Int × Edge)} {other : Edge}
    (ready : Paths fee scope loans i ps xs K (cases.map Prod.snd ++ [other]) ds) :
    ∃ e, Semantics.select key cases (some other) = some e ∧
      Continues loans i ps e xs s (select key (cases.map Prod.fst) ds s) K scope fee := by
  induction cases generalizing ds with
  | nil => exact ⟨other,rfl,direct ready s⟩
  | cons pair cases ih =>
    rcases pair with ⟨v,e⟩
    cases ready with
    | cons go rest =>
      by_cases equal : key = v
      · exact ⟨e,by simp [Semantics.select,equal],by simpa [select,equal] using go s⟩
      · obtain ⟨next,chosen,after⟩ := ih rest
        exact ⟨next,by simpa [Semantics.select,equal] using chosen,by simpa [select,equal] using after⟩

omit m in
private theorem rawPath {src : Index} {types : List ScalarType} {key : Int} {ty : ScalarType}
    (element : src.slot.element types = some src.element) (path : src.path s = .buffer key ty) :
    src.path s = .buffer key src.element := by
  have eq : (src.path s).element types = some src.element := by
    unfold Index.path
    cases h : src.slot <;> rw [h] at element <;> exact element
  rw [path,CellPath.element] at eq
  rw [path,Option.some.inj eq]

theorem sound (cap : Nat) {mode : Correctness} (le : scope ≤ .full mode) {es a} {slots : List Procedure} (bound : Link.Supplied Implements i slots)
    (typed : i.body.imports = slots.map Procedure.signature) (p : TypedStatement loans i c ps a es qs) (exit : exitOK i.body qs a)
    (ready : Paths fee scope loans i qs xs K (edges a) ds) (can : compatible (slots.map Procedure.effect) fee a = true) :
    Executes loans i c ps xs s (action cap mode slots i.body.cfg.signature i.body.fields.length (cells xs) K ds s a) K scope
      (charge cap (slots.map Procedure.effect) fee a) := by
  cases a with
  | fault => exact impossible
  | call k args d =>
    rw [action]
    cases atSlot : slots[k]? with
    | none => exact impossible
    | some slot =>
      cases route : d.resume with
      | pointer => exact impossible
      | direct e =>
        obtain ⟨callee,target,capacity,same,checked⟩ := bound k slot atSlot
        have sig : i.body.imports[k]? = some callee.body.cfg.signature := by
          rw [typed,List.getElem?_map,atSlot,same]; rfl
        simp only [← same,charge,List.getElem?_map,atSlot,Option.map_some,Option.getD_some]
        split
        · rename_i ok
          rw [edges,route] at ready
          refine learn fun valid => ?_
          unfold invoke pending
          simp only [← same]
          refine choose fun g => Executes.call (fee := fee) (api := slot.family g SpatialProp inferInstance)
            p target capacity sig ok.1 valid ?_ (checked g) (Scope.trans le (Scope.covers ok.2.2)) (by simpa [compatible,atSlot] using can) ?_
          · simpa [values,ofFields] using ok.2.1
          · intro r obs
            refine ⟨e,by rw [route]; rfl,?_⟩
            rw [vector_eq obs]
            exact direct ready _
        · exact impossible
  | ret => exact learn (Executes.ret p exit)
  | jump => exact Executes.advance p p.moveJump (direct ready s)
  | clear => exact Executes.advance p p.moveClear (direct ready s)
  | rmw => exact learn fun valid => Executes.advance p (p.moveRmw valid) (direct ready _)
  | assign => exact learn fun valid => Executes.advance p (p.moveAssign valid) (direct ready _)
  | guard => exact learn fun valid => Executes.advance p (p.moveGuard valid) (direct ready _)
  | switch test cases other =>
    obtain ⟨_,choice,after⟩ := selected (cases := cases) (key := test.eval s)
      (s := s) (other := other) ready
    exact Executes.advance p (p.moveSwitch choice) after
  | allocArray =>
    exact learn fun bound => Executes.allocArray p bound fun _ => direct ready _
  | copyArray =>
    exact choose fun r => learn fun size => Executes.copyArray
      (xs := r.values) (a := r.fromCap) (b := r.toCap) p size (direct ready s)
  | freeArray =>
    exact choose fun xs => Executes.freeArray (contents := xs) p (direct ready s)
  | allocate =>
    exact learn fun valid => Executes.allocate p valid fun _ => direct ready _
  | release nullable ty key e =>
    rw [action]
    cases nullable with
    | false =>
      exact learn fun valid => choose fun z => Executes.release (z := z) p valid (direct ready s)
    | true =>
      simp only [ite_true]
      split
      · rename_i absent
        exact (Executes.advance p (p.moveNone absent) (direct ready s)).weaken fee.release_covers
      · exact learn fun valid => choose fun z => Executes.release (z := z) p valid (direct ready s)
  | formIndex =>
    exact learn fun valid => choose fun capacity => choose fun xs => learn fun inside =>
      Executes.formIndex (capacity := capacity) (xs := xs) p valid inside fun _ => direct ready _
  | loadIndex dst src e =>
    rw [action]
    refine learn fun valid => ?_
    cases path : src.path s with
    | buffer key ty =>
      have eq := rawPath p.checked.2.1 path
      refine choose fun choice => ?_
      cases choice with
      | none =>
        refine choose fun v => ?_
        have step := Executes.load (v := v) p valid (fun _ => direct ready _)
        rw [eq] at step
        exact step
      | some r =>
        exact learn fun offset => Executes.loadBuffer (v := r.value) (keep := r.keep)
          (tail := r.tail) p valid eq offset fun _ => direct ready _
    | _ =>
      refine choose fun v => ?_
      have step := Executes.load (v := v) p valid (fun _ => direct ready _)
      rw [path] at step
      exact step
  | storeIndex dst value e =>
    rw [action]
    refine learn fun valid => learn fun fits => ?_
    cases path : dst.path s with
    | buffer key ty =>
      have eq := rawPath p.checked.2.1 path
      refine choose fun choice => ?_
      cases choice with
      | none =>
        refine choose fun v => ?_
        have step := Executes.store (v := v) p valid fits (direct ready s)
        rw [eq] at step
        exact step
      | some r =>
        exact learn fun room => Executes.storeBuffer (tail := r.tail)
          p valid eq room.1 room.2 fits (direct ready s)
    | _ =>
      refine choose fun v => ?_
      have step := Executes.store (v := v) p valid fits (direct ready s)
      rw [path] at step
      exact step

end

theorem Proves.row (cap : Nat) (u : OpenSource) (site : Site) (row : Inspection) (ds : List Demand)
    (check : inspect u.toSource site = .ok row)
    (successors : Successors u row.after (edges row.action) ds)
    (can : compatible (u.slots.map Procedure.effect) (alternatives ds) row.action = true) :
    Proves u site (condition cap u.mode u.slots u.body.cfg.signature u.body.fields.length row.action ds row.marks.steps) := by
  intro i code bound m xs K back scope le ih s
  have p := inspect_sound check
  have run := sound cap (s := s) le bound (by rw [code]; exact u.typed) (p.instruction i code) (by rw [code]; exact p.returned)
    (paths successors code bound le ih (HeapEffect.refl _)) can
  unfold condition
  rw [← code]
  exact atPoint_sound (by rw [code]; exact p.supported) run

run_meta Alaya.Language.audit [``Proves.row, ``sound]

end Svr.VC.Resource
