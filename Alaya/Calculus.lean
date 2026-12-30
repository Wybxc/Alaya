/-! Composition of judgments. An occurrence in a context, the formula
labelling it and a derivation from a context are different objects.
A logic supplies its own context product and interpretation of a sequent.
No structural capability follows from the syntax of a variable. -/
namespace Alaya

structure Calculus (A : Type) where
  derives : A → A → Prop
  unit : A
  join : A → A → A
  hyp : ∀ p, derives p p
  cut : ∀ {p q r}, derives p q → derives q r → derives p r
  pair : ∀ {p q r s}, derives p q → derives r s → derives (join p r) (join q s)

namespace Calculus

variable {A : Type} (c : Calculus A) {d x y p q : A}

/-- The first premise certifies a partition of the incoming context.
The producer may use only its share. The continuation receives the
produced occurrence alongside the untouched share. -/
theorem bind (split : c.derives d (c.join x y)) (produce : c.derives x p)
    (body : c.derives (c.join p y) q) : c.derives d q :=
  c.cut split (c.cut (c.pair produce (c.hyp y)) body)

def CanCopy (p : A) := c.derives p (c.join p p)
def CanDrop (p : A) := c.derives p c.unit

/-- Two independent proofs are needed to support unrestricted use. -/
structure Reusable (p : A) : Prop where
  copy : c.CanCopy p
  drop : c.CanDrop p

def ordinary : Calculus Prop where
  derives p q := p → q
  unit := True
  join := And
  hyp _ h := h
  cut f g h := g (f h)
  pair f g h := ⟨f h.1, g h.2⟩

theorem ordinary_reusable (p : Prop) : ordinary.Reusable p :=
  ⟨fun h => ⟨h,h⟩, fun _ => trivial⟩

end Calculus
end Alaya
