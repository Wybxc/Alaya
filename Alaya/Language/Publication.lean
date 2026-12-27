import Alaya.Language.SequenceReview

/-! Recover the exact rule returned by successful publication, including
its native name. The canonical printer can then compute the next input
without executing proofs or inventing provisional authority. -/
namespace Alaya.Language.Review
open Alaya Alaya.Proof Alaya.Proof.Acceptance
open Lean (MetaM Name)

variable {s : Session} {w w' : World} {i : Input} {out : Name}
    {env : Proof.Environment} {q : Claim} {id : String} {decl : Lean.Declaration}
    {d : Proof.Certificate} {r : Rule} {t : Plan} {answers : List Answer}

def asRule (q : Claim) (id : String) (name : Name) : Rule :=
  ⟨id, q.params, q.context.close q.target, name⟩

theorem published (run : Runs s (publishJudgment env q id out decl) w r w') :
    r = asRule q id out := by
  unfold publishJudgment at run
  obtain ⟨_, _, _, run⟩ := bind_ok run
  obtain ⟨_, _, _, run⟩ := bind_ok run
  obtain ⟨_, _, _, run⟩ := bind_ok run
  obtain ⟨_, _, _, run⟩ := bind_ok run
  split at run
  · exact (failed run).elim
  · obtain ⟨_, _, _, run⟩ := bind_ok run
    obtain ⟨_, _, _, run⟩ := bind_ok run
    exact (pure_ok run).1.symm

theorem installed_rule (run : Runs s (install env q d id out) w r w') :
    r = asRule q id out := by
  obtain ⟨_, _, _, exported⟩ := installed run
  exact published exported

def ruleOf (t : Plan) (out : Name) : Rule := asRule t.claim t.claim.name out

private theorem root_rule {o : Obligation} {closeAs : Option String}
    (run : Runs s (installRoot env o closeAs d out) w (r, answers) w') :
    r = ruleOf (.direct o closeAs) out := by
  unfold installRoot at run
  dsimp only at run
  obtain ⟨_, _, used, run⟩ := bind_ok run
  obtain ⟨_, _, _, run⟩ := bind_ok run
  have eq := installed_rule used
  cases (pure_ok run).1
  cases closeAs <;> exact eq

variable {xs : List Answer}

/-- Direct roots and assembled roots both publish the root claim. The
private rules used to assemble it do not escape into the next input. -/
theorem installed_root (run : Runs s (t.installAll env xs out) w (r, answers) w') :
    r = ruleOf t out := by
  unfold Plan.installAll at run
  dsimp only at run
  split at run
  · obtain ⟨_, _, err, _⟩ := bind_ok run
    exact (failed err).elim
  · obtain ⟨_, _, _, rest⟩ := bind_ok run
    cases t with
    | direct job alias =>
      dsimp only at rest
      split at rest
      · exact root_rule rest
      · exact (failed rest).elim
    | assemble root jobs assembly =>
      dsimp only at rest
      obtain ⟨_, _, _, rest⟩ := bind_ok rest
      obtain ⟨_, _, checked, rest⟩ := bind_ok rest
      obtain ⟨_, _, _, rest⟩ := bind_ok rest
      cases (pure_ok rest).1
      exact installed_rule checked

theorem explicit_rule (run : Runs s (t.checkExplicit env out) w (r, answers) w') :
    r = ruleOf t out := by
  unfold Plan.checkExplicit at run
  split at run
  · obtain ⟨_, _, _, check⟩ := bind_ok run
    exact installed_root check
  · obtain ⟨_, _, err, _⟩ := bind_ok run
    exact (failed err).elim

theorem expanded_rule (run : Runs s (t.checkExpanded env xs out) w (r, answers) w') :
    r = ruleOf t out := by
  unfold Plan.checkExpanded at run
  obtain ⟨_, _, _, check⟩ := bind_ok run
  exact installed_root check

theorem review_rule {p : Program} {submitted : Option (List Answer)}
    {action : MetaM (Rule × List Answer)}
    (ready : review i p submitted out = .ok (t, action))
    (run : Runs s action w (r, answers) w') : r = ruleOf t out := by
  unfold review at ready
  obtain ⟨_, _, more⟩ := bindOk ready
  obtain ⟨_, _, done⟩ := bindOk more
  cases done
  obtain ⟨⟨_, _⟩, _, check, rest⟩ := bind_ok run
  obtain ⟨_, _, _, rest⟩ := bind_ok rest
  cases (pure_ok rest).1
  cases submitted with
  | none => exact explicit_rule check
  | some => exact expanded_rule check

run_meta Alaya.Language.audit [``published, ``installed_rule, ``installed_root, ``explicit_rule, ``expanded_rule,
  ``review_rule]
#print axioms review_rule

end Alaya.Language.Review
