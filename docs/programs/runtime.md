# By-value semantics

`experiments/expression-transforms/programs/expressions/src/simplifier.rs` is the module compiled into the search tool.
Its fixed prelude contains the four constructors and their Rust field types.
`Transforms.Runtime.render` prints the entire file from a small syntax with three locals,
match arms, by-value moves, dereferencing an owned box, recursive calls, boxing,
let and zero testing. `linked` proves string equality to the included module
using kernel reduction. Lake tracks the source as a build input. This deliberately
restrictive translation check rejects formatting changes too.

`run` interprets this syntax. A local contains an owned tree, a box, or no value.
A move invalidates the slot. Matching a binary node transfers its boxes to the
arm. Operands evaluate from left to right. Only owned, disjoint finite trees
with no custom destructors occur. Box allocation is fresh by construction,
and neither addresses nor allocator effects are observable in this fragment.
There is no machine arithmetic on the payload. `Valid` checks signed 64-bit
constants and 64-bit indices. The logic evaluates with mathematical integers
in arbitrary total environments.

The [type model](models.md) connects these checks to Rust trait selection.
`CompilerTest.Model.valid_iff` identifies exactly the expressions representable by
an owned tree. Both visitors preserve that representation on actual runs.

The checked chain is

* `computes` characterizes every call-depth budget. Below tree height execution
  exhausts the budget. At or above it the result agrees exactly with the Alaya
  expression function. No invalid move occurs.
* The [Rust induction](../../examples/laws/src/simplify_law.rs) exhibits
  both recursive results and the evaluation of the smart constructor
  in separate steps of the addition case. `Checked.eval_simplify`
  replays the fixed obligations and their assembly. An
  [alternate presentation](../../tests/integration/laws/corpus/simplifier/named.rs) names the
  equality proofs under the same rule ceiling.
  The [addition helper](../../examples/laws/src/smart_add.rs) proves
  the key evaluation rule by a separate split on the shape of the
  right tree. [Its verifier](../../experiments/expression-transforms/lean/Transforms/Runtime/SmartProof.lean) excludes
  the existing evaluation rule. The [provider comparison](replay.md#replacing-the-proof-of-the-smart-constructor)
  holds the caller and its evidence fixed.
  [Correct.lean](../../experiments/expression-transforms/lean/Transforms/Runtime/Correct.lean) checks this proof against the
  independently written target `model_sound` and inspects actual proof terms
  along the path to `correct`. The original model derivation has its
  own [independent upstream replay](../../tests/lean/AlayaTest/ModelReplay.lean).
* `correct` proves both source linkage and refinement. For every valid input
  and every normal return, the output is representable and has the same
  evaluation for **every** environment. `total` and `deterministic` apply
  to the abstract interpreter. `callable` derives the logical contract.

Trust remains in the interpretation of this Rust subset, the fixed module
wrapper and name resolution, the 64-bit target, the compiler, and the connection
of compiler output to the machine. Stack limits, allocation failure and aborts
are outside the normal-return guarantee. A theorem about total execution in
this idealized model cannot promise that a concrete process always returns.

The wrong arm in `dropLeft` is a program in the same syntax. Its rendering
differs from the compiled source, and running it on variable zero plus zero
returns zero at depth two. The environment constantly equal to one refutes
semantic preservation.

## Driver

[The driver](compiler.md) checks the target width and the entry signature
of the actual compiled crate. The [HIR projector](../../tests/differential/compiler/driver/src/trees.rs)
uses resolved local bindings, variants and calls to build the program.
Lean decodes the saved JSON as a typed `Program`,
uses that value directly in `run` and checks the renderer and crate root.
JSON decoding and source parsing are candidate generators. Fidelity is
checked on the re-rendered module. This is a source semantics, without a
formal simulation of rustc MIR, stack unwinding, drop glue or generated
machine code.
