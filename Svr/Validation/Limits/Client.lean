import Svr.Validation.Limits.Public

/-! Runtime client with a pure relational trace. No provider implementation
or choice of a mathematical witness occurs in this module. -/
namespace Svr.Limits.Client
open Alaya.Language

abbrev Fn := Int → Int → Int
def word (x : Int) : Prop := -2147483648 ≤ x ∧ x ≤ 2147483647

def Implements (v : Revision) (f : Fn) : Prop :=
  ∀ x y, guarantee v x y (f x y) ∧ (word x → word y → word (f x y))

def post (a b c result : Int) : Prop := cap a b result ∧ cap b c result

/-- The universal continuation the runtime client needs. -/
def WP (v : Revision) : Prop :=
  ∀ a b c mid top, guarantee v a b mid → guarantee v mid c top → post a b c top

/-- Bind each result with its postcondition at the same lexical point
as the corresponding invocation, so an intervening proof can only
refer to calls already made. -/
def InOrder (v : Revision) : Prop :=
  ∀ a b c mid, guarantee v a b mid → ∀ top, guarantee v mid c top → post a b c top

theorem inOrder_iff (v : Revision) : InOrder v ↔ WP v :=
  ⟨fun h a b c mid top first second => h a b c mid first top second,
   fun h a b c mid first top second => h a b c mid top first second⟩

theorem combined (v : Revision) (p : InOrder v) : WP v :=
  (inOrder_iff v).mp p

theorem wp_iff (v : Revision) : WP v ↔ ∀ a b c,
    (contract v).call (a,b) fun mid =>
      (contract v).call (mid,c) (post a b c) := by
  constructor
  · exact fun h a b c => ⟨trivial, fun mid p => ⟨trivial, fun top q => h a b c mid top p q⟩⟩
  · exact fun h a b c mid top p q => ((h a b c).2 mid p).2 top q

/-- Slots are counted backwards from the most recent binding, as in
the lexical part of the proof program. -/
inductive Arg where
  | a | b | c
  deriving DecidableEq, Repr

def Arg.index : Arg → Nat
  | .a => 2 | .b => 1 | .c => 0

def Arg.value (a b c : Int) : Arg → Int
  | .a => a | .b => b | .c => c

def Arg.print : Arg → String
  | .a => "a" | .b => "b" | .c => "c"

structure Chain where
  first : Arg
  second : Arg
  last : Arg
  deriving Repr

def code : Chain := ⟨.a, .b, .c⟩

def Chain.trace (p : Chain) : List Invocation := [
  ⟨"limits::maximum", [], [.var p.first.index, .var p.second.index]⟩,
  ⟨"limits::maximum", [], [.var 0, .var (p.last.index + 1)]⟩]

def Chain.render (p : Chain) :=
  "use limits::maximum;\n\npub fn three(a: i32, b: i32, c: i32) -> i32 {\n" ++
  "    let mid = maximum(" ++ p.first.print ++ ", " ++ p.second.print ++ ");\n" ++
  "    maximum(mid, " ++ p.last.print ++ ")\n}\n"

def Chain.execute (p : Chain) (f : Fn) (a b c : Int) : Int :=
  let read := Arg.value a b c
  let mid := f (read p.first) (read p.second)
  f mid (read p.last)

def root :=
  "#![forbid(unsafe_code)]\n\nmod consumer;\npub use consumer::three;\n\n" ++
  "#[cfg(feature = \"proofs\")]\ninclude!(\"proofs.rs\");\n"

def Correct (file crate : String) (f : Fn) : Prop :=
  file = code.render ∧ crate = root ∧ ∀ a b c, word a → word b → word c →
    let top := code.execute f a b c
    word top ∧ post a b c top

theorem link {v : Revision} (checked : WP v) (f : Fn) (implementation : Implements v f)
    (file crate : String) (linked : file = code.render) (dispatch : crate = root) :
    Correct file crate f := by
  refine ⟨linked, dispatch, ?_⟩
  intro a b c ha hb hc
  obtain ⟨ab, safe⟩ := implementation a b
  obtain ⟨last, done⟩ := implementation (f a b) c
  exact ⟨done (safe ha hb) hc, checked _ _ _ _ _ ab last⟩

run_meta Alaya.Language.audit [``inOrder_iff, ``combined, ``wp_iff, ``link]

end Svr.Limits.Client
