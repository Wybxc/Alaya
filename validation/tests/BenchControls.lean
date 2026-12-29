import Bench.Reflection

open ProofBench

example : (Batch.leaf 4 false true false).check = false := rfl
example : (Batch.leaf 4 true true true).check = false := rfl
