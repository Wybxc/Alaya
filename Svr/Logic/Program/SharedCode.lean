import Svr.Logic.Program.SharedFrame
import Svr.Logic.Typing.Block
import Svr.Logic.Derived.Return

/-! Instruction proofs for a compiled Rust worker. Each step consumes
the ordinary Rust access and loan checks. The observed cell is refreshed
before each instruction. Only locals are stable across a context switch. -/
namespace Svr.Logic.Spatial.Shared
open Svr.Semantics Svr.Rust Svr.Spec LifetimeLogic Memory
open Svr.Semantics.Boundary (Expr Physical toVal)
open Radium (Heap)

/-- A proof at a program point records the current permission ledger.
The rank can stay constant in a partial-correctness proof. -/
abbrev States := Nat → TypingContext → Values → Prop

inductive Instruction (x : Cell) (mode : Correctness) (post : Values → Prop)
    (loans : Schedule) (i : Image) (R : States) (n : Nat) (site : TypingContext)
    (s : Values) : Prop where
  | move {events target after m} :
      TypedStep loans i site s events target after →
      0 ∈ target.control.storage.initialized → x.inv (after 0) →
      (mode = .total → m < n) → R m target after →
      Instruction x mode post loans i R n site s
  | ret {xs es qs} :
      TypedStatement loans i site.control site.live (.ret xs) es qs →
      Returned i.body.cfg.signature qs → (mode = .total → 1 < n) →
      post (values s xs) → Instruction x mode post loans i R n site s

def Closed (x : Cell) (mode : Correctness) (post : Values → Prop)
    (loans : Schedule) (i : Image) (R : States) : Prop :=
  ∀ {n site s}, R n site s → ∀ v, x.inv v →
    Instruction x mode post loans i R n site (refresh s v)

variable {x : Cell} {mode : Correctness} {post : Values → Prop}
  {loans : Schedule} {i : Image} {R : States} {n : Nat} {site : TypingContext}
  {s : Values} {h : Heap} {v : Int} {f : Frame}

def returning (x : Cell) (r : Output) : Local x where
  thread := ⟨.active (.returning r []),1⟩

def finished (x : Cell) (r : Output) : Local x where
  thread := ⟨.value r,0⟩

theorem complete {r : Output} (ok : post r.observation) :
    Safe mode (fun o => post o.observation) (returning x r) := by
  refine Safe.intro ⟨by simp [returning,toVal],?_⟩
  intro _ h v valid _ fit _
  refine ⟨finished x r,h,v,.finish,valid,trivial,.idle rfl rfl fit,
    fun _ => Nat.zero_lt_succ _,Safe.intro ⟨?_,?_⟩⟩
  · intro o eq
    cases Option.some.inj (show some r = some o from eq)
    exact ok
  · simp [finished,toVal]

theorem Cell.Valid.retire (live : x.Valid h v) (old : Before f.first x.field.region) :
    x.Valid (h.close f.span) v := by
  obtain ⟨⟨repr,bytes,a⟩,read,law⟩ := live
  have kept := a.close (span := f.span) old
  exact ⟨⟨repr,bytes,kept⟩,by simpa [Field.load,kept.read,a.read] using read,law⟩

/-- Close possibly cyclic code under the single-thread rule. The
postcondition concerns the result of this particular return, including
the value seen at its last observation, not the value at the join. -/
theorem Closed.safe (closed : Closed x mode post loans i R)
    (one : i.body.cfg.signature.ownedTypes = [x.field.type])
    (iso : Isolated x f) (init : R n site s) :
    Safe mode (fun o => post o.observation) (active iso i site.control s n) := by
  let K := fun o : Output => post o.observation
  let stages := fun p : Local x =>
    (∃ n site s, R n site s ∧ p = active iso i site.control s n) ∨ Safe mode K p
  refine ⟨stages,.inl ⟨_,_,_,init,rfl⟩,?_⟩
  rintro p (⟨rank,atSite,old,atState,rfl⟩ | ok)
  · refine ⟨by simp [active,toVal],?_⟩
    intro _ h v live hold fit room
    change Holds i.body f h atSite.control (refresh old v) at hold
    cases closed atState v live.law with
    | @move es target after m step initialized law less next =>
      obtain ⟨t,physical,_,dst,kept,shape⟩ := step f h [] [] hold
      have valid := iso.current dst initialized law
      refine ⟨active iso i target.control after m,t,after 0,
        Physical.compute physical,valid,?_,.move iso fit kept shape rfl rfl rfl,less,
        .inl ⟨_,_,_,next,rfl⟩⟩
      exact iso.refresh dst valid (fun _ _ a => a)
    | @ret xs es qs p allowed less final =>
      obtain ⟨read,_,_⟩ := hold.exit p.checked
      let r := output i.body.cfg.signature (f.pointers i.body atSite.control) (values (refresh old v) xs)
      have step : Step ⟨running i atSite.control f [],h⟩ es ⟨.returning r [],h.close f.span⟩ :=
        p.actual hold (by simp [advance,read,r])
      have oldCell := hold.old x.field (by
        obtain ⟨ls,eq,_⟩ := iso
        simp [eq,one])
      exact ⟨returning x r,h.close f.span,v,Physical.compute step,
        live.retire oldCell,trivial,.retire rfl rfl rfl,less,
        .inr (complete (r := r) final)⟩
  · exact ok.unfold.mono fun _ => Or.inr

/-- A worker accepts a shared reference to a single atomic word as
its first argument. It may take additional arguments by value. -/
structure Arguments (x : Cell) (sg : Signature) (s : Values) : Prop where
  atomic : sg.parameters.head?.any (fun t => t.sharedRef && t.target.isAtomic) = true
  one : sg.ownedTypes = [x.field.type]
  tail : sg.tail = [0]
  byValue : 0 ∉ sg.byValue
  placed : Placed sg.owners [x.field]
  arity : s.data.length = sg.inputs.length
  valid : ∀ v, x.inv v → fits (refresh s v) 0 sg.inputs

theorem Arguments.retarget {sg other : Signature} (args : Arguments x sg s)
    (same : other.parameters = sg.parameters) : Arguments x other s := by
  cases sg
  cases other
  cases same
  exact ⟨args.atomic,args.one,args.tail,args.byValue,args.placed,args.arity,args.valid⟩

/-- The old input observation need not equal the cell contents when
the thread finally starts. The interpreter copies only by-value fields. -/
theorem Arguments.entry {sg : Signature} (args : Arguments x sg s) (live : x.Valid h v) :
    Supplies sg h [x.field] (refresh s v) := by
  refine ⟨ready_cons.mpr ⟨live.live,.nil _,by simp⟩,args.one.symm,?_,args.placed⟩
  simp [loadFields,live.load,args.tail]

theorem Arguments.fresh (args : Arguments x i.body.cfg.signature s) (v : Int) (h : Heap) :
    enterFrame i.body h [x.field] s = enterFrame i.body h [x.field] (refresh s v) := by
  have eq : i.body.cfg.signature.byValue.map s.get =
      i.body.cfg.signature.byValue.map (refresh s v).get := by
    apply List.map_congr_left
    rintro (_|j) mem
    · exact (args.byValue mem).elim
    · exact (get_refresh_succ s v j).symm
  unfold enterFrame
  simp only [eq]

def call (x : Cell) (i : Image) (s : Values) (rank : Nat) : Local x where
  thread := ⟨.call i ⟨s,[x.field]⟩,rank+1⟩
  need := objectCost i.body.cfg.objects

structure Worker (x : Cell) (mode : Correctness) (post : Values → Prop)
    (i : Image) (s : Values) (rank : Nat) : Prop where
  layout : WellFormed i.body
  args : Arguments x i.body.cfg.signature s
  proof : ∃ loans R, validateSchedule i.body loans = .ok () ∧
    Trace [] (acquire i.body) (roots i.body) ∧ Closed x mode post loans i R ∧
    ∀ v, x.inv v → R rank ⟨i.body.entry,roots i.body⟩
      (gather (refresh s v) i.body.cfg.signature.order)

theorem Worker.safe (worker : Worker x mode post i s n) :
    Safe mode (fun r => post r.observation) (call x i s n) := by
  obtain ⟨loans,R,_,_,closed,first⟩ := worker.proof
  refine Safe.intro ⟨by simp [call,toVal],?_⟩
  intro _ h v live _ _ room
  obtain ⟨f,t,eq,e⟩ := Memory.enter worker.layout room (worker.args.entry live) (worker.args.valid v live.law)
  have startAt : start i h [x.field] s = some ⟨running i i.body.entry f [],t⟩ := by
    rw [start,worker.args.fresh (i := i) v h,eq]
    rfl
  have now : x.Valid t v :=
    ⟨Keeps.available e.saved (by simp) live.live,(Keeps.load e.saved (by simp) live.live).trans live.load,live.law⟩
  have iso := (isolated e).1
  let z := gather (refresh s v) i.body.cfg.signature.order
  refine ⟨active iso i i.body.entry z n,t,v,Physical.call (args := ⟨s,[x.field]⟩) (m := ⟨running i i.body.entry f [],t⟩) startAt,now,
    iso.refresh e.holds now (fun _ _ a => a),.enter e rfl rfl rfl,
    fun _ => Nat.lt_succ_self _,closed.safe worker.args.one iso (first v live.law)⟩

theorem workers {j : Image} {other : Values → Prop} {u : Values} {m : Nat}
    (left : Worker x mode post i s n) (right : Worker x mode other j u m)
    (live : x.Valid h v)
    (room : Room h (objectCost i.body.cfg.objects + objectCost j.body.cfg.objects)) :
    Guarantee mode (.seq (.fork (.call j ⟨u,[x.field]⟩)) (fun _ => .call i ⟨s,[x.field]⟩))
      h (fun r => post r.observation) :=
  guarantee left.safe right.safe rfl rfl live trivial trivial fits_empty fits_empty
    separate_empty room

end Svr.Logic.Spatial.Shared
