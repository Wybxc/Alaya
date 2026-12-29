import Alaya.Module.Fact
import Alaya.Spec.Definition

namespace AlayaTest.Locality
open Alaya

private def atom (name : Id) : Decl [] := ⟨name, name, none, 0, .prop⟩

def model (p q : Prop) : Library TypeInterp.empty :=
  ⟨[⟨atom "p", fun _ => p⟩, ⟨atom "q", fun _ => q⟩]⟩

def original : Fact (model True True).interp where
  id := "p.intro"
  params := 0
  statement := readTerm (model True True).sig 0 [] (.const "p") .prop rfl
  proof _ := True.intro

/-- Changing q is immaterial for every term supported by p, at every type. -/
theorem p_unchanged (p q q' : Prop) : AgreeOn (model p q).interp (model p q').interp
    ((∅ : IdSet).insert "p") := by
  refine ⟨rfl, ?_⟩
  rintro ⟨d, hd⟩ used θ
  have hm : d = atom "p" ∨ d = atom "q" :=
    (List.mem_cons.mp (show d ∈ [atom "p", atom "q"] from hd)).imp_right List.mem_singleton.mp
  rcases hm with rfl | rfl
  · rfl
  · exact False.elim ((show "q" ∉ (∅ : IdSet).insert "p" by decide) used)

def after : Fact (model True False).interp :=
  original.transport (p_unchanged True True False)

example : after.statement.erase = original.statement.erase := rfl

/-- IDs and schemes stayed the same, but transporting this fact would prove False. -/
example : ¬AgreeOn (model True True).interp (model False True).interp
    original.statement.support := by
  intro h
  exact (original.transport h).proof Fin.elim0

def predicate : SpecFn where
  id := "constant"
  args := [.prop]
  result := .prop
  body := .const "p"

def checked := predicate.read (model True True).sig

example : checked.entry (model True False).interp = checked.entry (model True True).interp :=
  checked.entry_congr (p_unchanged True True False)

#guard checked.term.support.toList == ["p"]
#guard (Raw.lam .prop (.app (.const "p") (.const "p"))).support.toList == ["p"]
#guard (Raw.lam (.con "List" [.con "Nat"]) (.const "f" [.con "Bool"])).typeIds.toList ==
  ["Bool", "List", "Nat"]

end AlayaTest.Locality
