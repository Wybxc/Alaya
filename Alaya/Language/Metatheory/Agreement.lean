import Alaya.Language.Metatheory.Review

/-! Compare two explicit presentations after elaboration. Keep the complete
judgment, path, site, local names, strategy and the actual derivation.
The authored expressions themselves are allowed to differ. -/
namespace Alaya.Language.Review
open Alaya Alaya.Proof

def interface (job : Obligation) : Obligation := {job with authored := none}

structure Agreement (env : Proof.Environment) (xs ys : List Obligation) : Prop where
  same : xs.map interface = ys.map interface
  explicit : ∃ answers, Fixed env xs answers ∧ Fixed env ys answers

namespace Agreement
variable {env : Proof.Environment} {xs ys : List Obligation} {x y : Obligation}
  {d : Proof.Certificate}

theorem empty : Agreement env [] [] := ⟨rfl, [], .nil, .nil⟩

theorem cons (same : interface x = interface y)
    (left : Refine.work env x = .ok (.fixed x d))
    (right : Refine.work env y = .ok (.fixed y d))
    (rest : Agreement env xs ys) : Agreement env (x :: xs) (y :: ys) := by
  obtain ⟨answers, lx, ly⟩ := rest.explicit
  have path := congrArg Obligation.path same
  change x.path = y.path at path
  refine ⟨by simp only [List.map_cons, same, rest.same], ⟨x.path, d⟩ :: answers,
    .cons left lx, ?_⟩
  rw [path]
  exact .cons right ly

theorem size (h : Agreement env xs ys) : xs.length = ys.length := by
  simpa using congrArg List.length h.same

private theorem lookup {answers : List Answer} {i : Nat}
    (fixed : Fixed env xs answers) (pos : xs[i]? = some x) :
    ∃ d, answers[i]? = some ⟨x.path, d⟩ ∧ Refine.work env x = .ok (.fixed x d) := by
  induction fixed generalizing i with
  | nil => simp at pos
  | @cons job cert _ _ assigned _ ih =>
    cases i with
    | zero =>
      have e : job = x := Option.some.inj pos
      cases e
      exact ⟨cert, rfl, assigned⟩
    | succ i => exact ih (i := i) pos

theorem same_checker (h : Agreement env xs ys) {i : Nat}
    (atLeft : xs[i]? = some x) (atRight : ys[i]? = some y) :
    interface x = interface y ∧
    ∃ d, Refine.work env x = .ok (.fixed x d) ∧ Refine.work env y = .ok (.fixed y d) ∧
      ∀ name, validate env x.claim d name = validate env y.claim d name := by
  have site := congrArg (fun zs => zs[i]?) h.same
  simp only [List.getElem?_map, atLeft, atRight, Option.map_some, Option.some.injEq] at site
  obtain ⟨answers, lx, ly⟩ := h.explicit
  obtain ⟨cert, l, xok⟩ := lookup lx atLeft
  obtain ⟨other, r, yok⟩ := lookup ly atRight
  rw [l] at r
  have deq := congrArg Answer.evidence (Option.some.inj r)
  change cert = other at deq
  subst other
  have claim := congrArg Obligation.claim site
  change x.claim = y.claim at claim
  exact ⟨site, cert, xok, yok, fun name => congrArg (fun q => validate env q cert name) claim⟩

end Agreement
run_meta Alaya.Language.audit [``Agreement.empty, ``Agreement.cons, ``Agreement.size, ``Agreement.same_checker]
#print axioms Agreement.same_checker
end Alaya.Language.Review
