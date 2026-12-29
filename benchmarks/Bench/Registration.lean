import Alaya.Spec.Local

/-! Registration workload from Alaya #1. Run explicitly with
`lake exe registrationBench`. The first round warms the allocator. -/

open Alaya

namespace Bench

def identity (trial i : Nat) : SpecFn where
  id := s!"id{trial}_{i}"
  args := [.prop]
  result := .prop
  body := .var 0

@[noinline] def bare (trial : Nat) (lib : Library TypeInterp.empty) : Nat → Nat
  | 0 => lib.entries.length
  | i + 1 =>
    match (identity trial i).check lib.sig with
    | .ok d => bare trial (lib.define d) i
    | .error _ => 0

@[noinline] def indexed (trial : Nat) (r : ValidRegistry TypeInterp.empty) : Nat → Nat
  | 0 => r.decls.length
  | i + 1 =>
    match (identity trial i).checkWith r with
    | .ok d =>
      match r.define d with
      | .ok next => indexed trial next i
      | .error _ => 0
    | .error _ => 0

@[noinline] def bySupport (trial : Nat) (r : ValidRegistry TypeInterp.empty) : Nat → Nat
  | 0 => r.decls.length
  | i + 1 =>
    match r.register (identity trial i) with
    | .ok next => bySupport trial next i
    | .error _ => 0

def empty : ValidRegistry TypeInterp.empty := ValidRegistry.read ⟨[]⟩

private def time (label : String) (run : Nat → Nat) (trial n : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let count := run n
  if count != n then throw (IO.userError s!"{label} failed on {n} definitions")
  let stop ← IO.monoNanosNow
  IO.println s!"{label},{trial},{n},{(stop - start) / 1000}"

end Bench

def main : IO Unit := do
  IO.println "method,trial,definitions,microseconds"
  for trial in [:4] do
    for n in [128, 256, 512, 1024, 2048, 4096, 8192, 16384] do
      if n ≤ 1024 then
        Bench.time "bare" (Bench.bare trial ⟨[]⟩) trial n
      Bench.time "indexed" (Bench.indexed trial Bench.empty) trial n
      Bench.time "local" (Bench.bySupport trial Bench.empty) trial n
