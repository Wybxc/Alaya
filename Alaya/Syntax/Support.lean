import Alaya.Syntax.Term

/-! Direct references only. The type and constant namespaces are independent. -/

namespace Alaya

abbrev IdSet := Std.TreeSet Id

def Raw.support : Raw → IdSet
  | .var _ => ∅
  | .const id _ => (∅ : IdSet).insert id
  | .app f x => f.support ∪ x.support
  | .lam _ body => body.support

mutual
def RawTy.typeIds : RawTy → IdSet
  | .param _ | .prop => ∅
  | .ctor id args => args.typeIds.insert id
  | .arr a b => a.typeIds ∪ b.typeIds

def RawArgs.typeIds : RawArgs → IdSet
  | .nil => ∅
  | .cons a ts => a.typeIds ∪ ts.typeIds
end

def Raw.typeIds : Raw → IdSet
  | .var _ => ∅
  | .const _ ts => ts.foldl (fun s a => s ∪ a.typeIds) ∅
  | .app f x => f.typeIds ∪ x.typeIds
  | .lam a body => a.typeIds ∪ body.typeIds

variable {s : Signature} {n : Nat}

/-- Free constant IDs. Repeated occurrences have a single entry, even under binders. -/
def Term.support {Γ : Ctx s n} {a : Ty s.types n} : Term s n Γ a → IdSet
  | .var _ => ∅
  | .const c _ => (∅ : IdSet).insert c.val.id
  | .app f x => f.support ∪ x.support
  | .lam body => body.support

@[simp] theorem Term.support_erase {Γ : Ctx s n} {a : Ty s.types n} (t : Term s n Γ a) :
    t.erase.support = t.support := by
  induction t <;> simp_all only [Term.erase, Raw.support, Term.support]

end Alaya
