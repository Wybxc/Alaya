import LifetimeLogic.Protocol

/-! Successful searches and transitions refine the relational lifetime rules. -/
namespace LifetimeLogic
open Permissions

variable {ps qs : Permissions}

theorem lookup_sound {h : Nat} {p : Permission} (ok : lookup ps h = .ok p) :
    p ∈ ps ∧ p.holder = h ∧ p.ready = true := by
  unfold lookup at ok
  split at ok <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  next found =>
    split at ok <;> simp_all
    subst p
    exact ⟨List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩

private theorem allowed_sound {shared : Bool} {owner : Option Token} {span : Span}
    (h : allowed shared ps owner span = true) :
    ∀ p ∈ ps, p.parent = owner → p.footprint.overlaps span → Compatible shared p := by
  intro p mem parent overlap
  cases shared with
  | false => simp [allowed,suspended p mem parent overlap] at h
  | true =>
    simp [allowed,readable] at h
    have pending := h p mem parent overlap
    cases mode : p.readOnly with
    | true => exact ⟨rfl,Or.inl mode⟩
    | false => cases eq : p.token <;> simp_all [Compatible,blocksRead]

theorem resolve_sound {shared : Bool} {holder : Option Nat} {offset width : Nat}
    {owner : Option Token} {span : Span}
    (ok : resolve ps holder offset width shared = .ok (owner,span)) :
    Permitted ps shared holder offset width owner span := by
  cases holder with
  | none =>
    simp [resolve, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok <;> simp at ok
    rcases ok with ⟨rfl, rfl⟩
    refine ⟨.inl ⟨rfl,rfl,rfl⟩, ?_⟩
    intro p mem par pos
    apply allowed_sound _ p mem par
    simp_all
  | some h =>
    cases found : lookup ps h with
    | error => simp [resolve, found, Bind.bind, Except.bind] at ok
    | ok p =>
      obtain ⟨mem, holder, ready⟩ := lookup_sound found
      simp [resolve, found, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
      split at ok <;> try simp at ok
      split at ok <;> try simp at ok
      split at ok <;> simp at ok
      rcases ok with ⟨rfl, rfl⟩
      subst h
      refine ⟨.inr ⟨p, mem, rfl, ready, by simp_all, rfl, by assumption, rfl⟩, ?_⟩
      intro q hq par pos
      apply allowed_sound _ q hq par
      simp_all

private theorem access_sound {shared : Bool} {h : Option Nat} {off : Nat} {span : Span}
    (ok : Operation.apply ps (.access shared h off span) = .ok qs) :
    Legal ps (.access shared h off span) qs := by
  rw [Operation.apply] at ok
  have eq : (if shared then read else Permissions.access) ps h off span.width =
      resolve ps h off span.width shared := by
    cases shared <;> rfl
  rw [eq] at ok
  cases found : resolve ps h off span.width shared with
  | error => simp [found, Bind.bind, Except.bind] at ok
  | ok pair =>
    rcases pair with ⟨owner,actual⟩
    simp [found, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok <;> simp_all
    subst_vars
    exact .access (resolve_sound found)

private theorem borrow_sound {id : Token} {h : Nat} {parent : Option Nat} {off : Nat}
    {span : Span} {ready shared : Bool} (ok : Operation.apply ps (.borrow id h parent off span ready shared) = .ok qs) :
    Legal ps (.borrow id h parent off span ready shared) qs := by
  rw [Operation.apply, grant] at ok
  simp [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  split at ok <;> try simp at ok
  next result grantOk =>
    split at ok <;> simp at ok
    subst qs
    split at grantOk <;> try simp at grantOk
    split at grantOk <;> try simp at grantOk
    cases found : resolve ps parent off span.width shared with
    | error => simp [found] at grantOk
    | ok pair =>
      rcases pair with ⟨owner,actual⟩
      simp [found] at grantOk
      subst result
      simp_all
      subst_vars
      exact .borrow (by simp_all) (by simp_all) (by simp_all) (resolve_sound found)

private theorem activate_sound {id : Nat} (ok : activate ps id = .ok qs) :
    Legal ps (.activate id) qs := by
  unfold activate at ok
  split at ok <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  next p found =>
    split at ok <;> try contradiction
    split at ok <;> first | contradiction | simp only [Except.ok.injEq] at ok
    subst qs
    simpa using Legal.activate (id := id) (List.mem_of_find?_eq_some found)
      (by simpa using List.find?_some found) (by simp_all) (by simp_all)

private theorem recover_sound {src dst : Nat} (ok : recover ps src dst = .ok qs) :
    Legal ps (.recover src dst) qs := by
  unfold recover at ok
  split at ok <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  next p found =>
    split at ok <;> try simp at ok
    split at ok <;> first | contradiction | simp only [Except.ok.injEq] at ok
    subst qs
    simpa using Legal.recover (src := src) (dst := dst) (List.mem_of_find?_eq_some found)
      (by simpa using List.find?_some found) (by simp_all) (by simp_all) (by simp_all)

private theorem release_sound {id : Nat} (ok : release ps id = .ok qs) :
    Legal ps (.release id) qs := by
  have empty := no_live_child ok
  unfold release at ok
  split at ok <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  next p found =>
    split at ok <;> try simp at ok
    split at ok <;> simp_all
    subst qs
    exact .release (List.mem_of_find?_eq_some found)
      (by simpa using List.find?_some found) (by assumption) empty

private theorem transfer_sound {src dst : Nat} {part : Option Span} (ok : transfer ps src dst part = .ok qs) :
    Legal ps (.move src dst part) qs := by
  cases found : lookup ps src with
  | error => simp [transfer, found, Bind.bind, Except.bind] at ok
  | ok p =>
    obtain ⟨mem, eq, ready⟩ := lookup_sound found
    let v := part.getD ⟨0,p.view.width⟩
    simp [transfer, found, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    split at ok <;> try simp at ok
    split at ok <;> try simp at ok
    cases live : access ps (some src) v.base v.width with
    | error => simp [v] at live; simp [live] at ok
    | ok pair =>
      rcases pair with ⟨owner,sub⟩
      have perm := resolve_sound (shared := false) live
      simp [v] at live
      simp only [live, Except.ok.injEq] at ok
      subst qs
      simpa using Legal.move (dst := dst) (part := part) mem eq ready (by simp_all) (v := v) rfl (by assumption) perm

theorem apply_sound {op : Operation} (ok : Operation.apply ps op = .ok qs) : Legal ps op qs := by
  cases op with
  | access => exact access_sound ok
  | borrow => exact borrow_sound ok
  | activate => exact activate_sound ok
  | recover => exact recover_sound ok
  | move => exact transfer_sound ok
  | release => exact release_sound ok

theorem replay_sound {ops : List Operation} (ok : replay ps ops = .ok qs) :
    Trace ps ops qs := by
  induction ops generalizing ps with
  | nil =>
    change Except.ok ps = Except.ok qs at ok
    cases ok
    exact .nil _
  | cons op ops ih =>
    cases found : Operation.apply ps op with
    | error => simp [replay, List.foldlM_cons, found, Bind.bind, Except.bind] at ok
    | ok next =>
      exact .cons (apply_sound found) (ih (ps := next) (by
        simpa [replay, List.foldlM_cons, found, Bind.bind, Except.bind] using ok))

theorem Trace.append {xs ys : List Operation} {rs : Permissions}
    (a : Trace ps xs qs) (b : Trace qs ys rs) : Trace ps (xs ++ ys) rs := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

end LifetimeLogic
