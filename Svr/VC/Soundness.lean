import Svr.VC.Rules
import Alaya.Language.Audit

/-! Proof-producing compilation of one row. Each case discharges the
premises of a spatial rule. A client only needs the provider's open
contract, never a replay of its implementation. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec Svr.Link LifetimeLogic

variable {loans : Schedule} {i : Image} {ps : Permissions} {ds : List Condition}
  {s : Values} {K : Values → Prop}

private theorem direct {e : Edge} (ready : Alternatives loans i ps [e] ds) (h : first ds s K) :
    Follows loans i ps e s K := by
  cases ready with
  | cons go _ => exact go s K h

private theorem selected {key : Int} {cases : List (Int × Edge)} {other : Option Edge}
    (ready : Alternatives loans i ps (cases.map Prod.snd ++ other.toList) ds)
    (h : casesVC key (cases.map Prod.fst) ds s K) :
    ∃ e, Semantics.select key cases other = some e ∧ Follows loans i ps e s K := by
  induction cases generalizing ds with
  | nil =>
    cases other with
    | none => cases ready; exact False.elim h
    | some e => exact ⟨e, rfl, direct ready h⟩
  | cons pair cases ih =>
    rcases pair with ⟨v,e⟩
    cases ready with
    | cons go rest =>
      by_cases equal : key = v
      · exact ⟨e, by simp [Semantics.select, equal], go s K (h.1 equal)⟩
      · obtain ⟨next, chosen, after⟩ := ih rest (h.2 equal)
        exact ⟨next, by simpa [Semantics.select, equal] using chosen, after⟩

private theorem delivery {d : Delivery} {out : Values} {width : Nat}
    (ready : Alternatives loans i ps (continuations d.resume) ds)
    (h : resumeVC i.body.fields.length width d ds s K out) :
    ∃ e, continuation out d.resume = some e ∧ Follows loans i ps e
      (resumed i.body.fields.length s d width out) K := by
  rcases d with ⟨lent,dest,result,resume⟩
  cases resume with
  | direct e => exact ⟨e,rfl,direct ready h⟩
  | pointer dst cases =>
    have ready' : Alternatives loans i ps (cases.map Prod.snd ++ (none : Option Edge).toList) ds := by
      simpa only [continuations, Option.toList, List.append_nil] using ready
    exact selected (key := out 0) ready' h

theorem action_sound {lib : Interface} {c es a qs}
    (linked : Linked lib i.targets) (slots : i.body.imports = lib.map PublicSpec.signature)
    (p : Instruction loans i c ps a es qs) (exit : exitOK i.body qs a)
    (ready : Alternatives loans i qs (edges a) ds)
    (h : actionVC lib i.body.fields.length ds s K a) : StmtWP loans i c ps s K := by
  cases a with
  | fault => exact False.elim h
  | ret xs => exact p.ret exit h
  | jump e => exact p.jump (direct ready h)
  | clear base width e => exact p.clear (direct ready h)
  | assign base ts rhs e => exact p.assign h.1 (direct ready (h.2 h.1))
  | guard test e => exact p.guard h.1 (direct ready (h.2 h.1))
  | switch test cases other =>
    obtain ⟨e,choice,after⟩ := selected (key := test.eval s) (cases := cases)
      (other := some other) (s := s) (K := K) ready h
    exact p.switch choice after
  | call slot args d =>
    rw [actionVC] at h
    cases get : lib[slot]? with
    | none => rw [get] at h; exact False.elim h
    | some api =>
      rw [get] at h
      obtain ⟨callee,target,provider⟩ := linked.lookup get
      have sig : i.body.imports[slot]? = some callee.body.cfg.signature := by
        simp [slots,get,provider.signature]
      refine p.call target sig ((provider.call (K := resumeVC i.body.fields.length
        api.signature.resultWidth d ds s K) h).mono ?_)
      rintro r ⟨valid,len,resume⟩
      refine ⟨valid,len,?_⟩
      rw [provider.signature]
      exact delivery ready resume

theorem Proves.row (u : Source) (lib : Interface) (site : Site) (row : Inspection)
    (ds : List Condition) (check : inspect u site = .ok row)
    (successors : Successors u lib row.after (edges row.action) ds) :
    Proves u lib site (condition lib u.body.fields.length site.control.pc row ds) := by
  intro id targets linked slots s K ok
  have p := inspect_sound check
  exact action_sound linked slots (p.instruction id targets) p.returned
    (successors id targets linked slots) (focus_next ok)

theorem certify {u : Source} {lib : Interface} {api : PublicSpec} {need : Condition}
    (checked : u.validate = .ok ()) (abi : u.body.cfg.signature = api.signature)
    (slots : u.body.imports = lib.map PublicSpec.signature)
    (initial : replay [] (acquire u.body) = .ok (roots u.body))
    (p : Proves u lib (entry u.body) need) (h : Discharged api need) :
    CFGCorrect u.body lib api := by
  intro id targets linked space
  have valid := Source.checkedLayout checked
  refine ⟨abi,valid,space,?_⟩
  intro s pre
  have stmt := p id targets linked slots _ _ (h s pre)
  rw [← abi] at stmt
  exact StmtWP.invoke valid (by rw [Image.body,abi]; exact pre.1) (Source.checkedSchedule checked)
    (replay_sound initial) stmt

run_meta Alaya.Language.audit [``Svr.Logic.Memory.assign_exact, ``Proves.row, ``action_sound, ``certify,
  ``inspect_sound, ``arrive_sound, ``Source.scriptAt, ``reservation_sound, ``replayEvents_sound,
  ``Audited.progress, ``Authorized.running, ``Covers.atPoint, ``AtPoint.reads, ``Covers.located,
  ``absent_forbids, ``Observations.permits, ``Observations.reads, ``Observations.expiry]

end Svr.VC
