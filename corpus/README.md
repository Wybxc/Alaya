# Proof Style Corpus

Can a reader identify the claim, the mathematical move and the reason
from the Rust file alone? These are design judgments about the examples.
We have no reader study.

| Read these together | What to look for | Current preference |
| --- | --- | --- |
| [trans](trans/README.md) | Do the premise names already tell the story? | Apply the equality inference directly. Check the dependency control. |
| [unpack](unpack/README.md) | Is a witness actually needed? | Pass the whole package when the predicate stays the same. |
| [two_steps](two_steps/README.md) | Where does discreteness enter? | Put the discrete lower bound next to the strict second edge. |
| [congruence](congruence/README.md) | Can we see exactly where the hypotheses enter? | Lift supplied equalities in order through visibly unchanged operations. |
| [compose](compose/README.md) | What does the client need to prove for an arbitrary witness? | Pass a two-step closure in reading order. Extract a lemma when its statement is useful. |
| [replacement](replacement/README.md) | What changes when one reason is expanded? | State the middle predicate if a reader would have to reconstruct it. Keep its proof local. |
| [map](map/README.md) | Which witness survives the call? | Pair pattern, then a direct pair for a one-use proof. Keep the predicate visible in the type. |
| [reverse_reverse](reverse_reverse/README.md) | Why does the head return to the front? | A calculation with a visible reversal of append. Carry the preceding endpoint. |
| [le_chain](le_chain/README.md) | Where are the joins? | Complete short rows, or a named intermediate inequality if reused. |
| [recursion](recursion/README.md) | How far from a transformation should its induction hypothesis be? | Call directly at a single change. State longer judgments where they help explain the new context. |
| [append_assoc](append_assoc/README.md) | Where does congruence apply? | Keep the single change under the head between two computations. |
| [filter_length_le](filter_length_le/README.md) | Which length grows in each case? | Name the two lengths and write each inequality beside its reason. |
| [transport](transport/README.md) | Can one see the induction step inside the computation? | Keep the one comparison in each branch between the endpoint equalities. |
| [decision](decision/README.md) | Which step depends on the test? | Name that bound, then read the three surrounding steps as a single calculation. |
| [zero](zero/README.md) | Which zero does the implementation test? | Separate the shape of the right child from the equation about its value. |
| [simplifier](simplifier/README.md) | Where does deleting zero enter the induction? | State the effect of the smart constructor separately from the two recursive calls. |
| [three](three/README.md) | Which public call justifies each bound? | Bind the value and its two inequalities together. Show the shared middle bound where it is used. |
| [variables](variables/README.md) | What must agree before the induction can start? | State the variable equation and keep each smaller subtree visible at the recursive use. |
| [environment](environment/README.md) | Why is this the right environment after substitution? | Name it once before induction and show the change of notation in the variable case. |
| [eval_subst](eval_subst/README.md) | Which parameters stay fixed and why does the environment change? | Pass both functions explicitly. Expose the variable case. |
| [substitution](substitution/README.md) | Which judgment survives a binder? | Show the lifted context and the rebuilt typing judgment before transporting it. |
| [preservation](preservation/README.md) | What type is preserved at each smaller reduction? | State the changing judgments and keep the beta argument local. |

## Reading across the comparisons

* Give a name to a mathematical change the reader would otherwise have to
  reconstruct. The lower bound in two steps and the function type in
  preservation earn their space. An extra name for a premise in trans
  would obscure the direct route.
* Keep the witness separate from what we know about it. Return a package
  unchanged if that is the whole argument. Open it when transforming
  its predicate or passing its witness to another lemma.
* Use calculations when the sequence of intermediate terms explains the
  proof. Two facts already in the right order can be easier to read as
  a call. The registered composition rule is a real dependency.
* A short hole can hide an essential idea. Show the lifted environment
  under a binder and how variables evaluate after substitution. Use
  explicit automation for equations that are routine in the intended
  library. The closed variants make that trade reversible.

## Controls

Each page has adjacent complete examples, with links to the standalone
files. We keep an independently installed reference declaration for
each exercise. The comparison includes the order and roles of arguments,
propositions, result type, polymorphism, names and structural annotation.
The explicit cross-crate versions use the same public API and
both exact client signatures. The older `upper_pair` names no
premise. Its replacement calls that premise `xy`. The comparison
checks the same two quantified statements against the older client.
The order exercise gives the reference chain a common local ID. Variants
run in separate modules, so a sibling proof never becomes a lemma.
The transitivity control removes a direct alias. The typing example
selects the STLC profile. Within each problem a fixed verifier profile
supplies available rules, and only earlier
checked helpers in the same file extend it. Actual citations can differ.
`infer()` in a value position requests deterministic matching. A proof
hole requests search. At a package pattern we bind an arbitrary logical
witness under its predicate.

The first comparison holds proof guidance fixed where possible and
changes the prose of the proof. A second comparison changes a reason to
`auto()` while keeping the surrounding text. On the list example we
also compare different decompositions into subgoals. Counts of holes
in those decompositions need not match. No timing or line-count claim
follows from the examples.

* **Replayed without search** means rustfmt, rustc staging, Rust lowering,
  comparison with the reference telescope, planning, and fresh Lean
  replay with an empty executable path and no answer file.
* **Replayed with explicit holes** also requires that search-disabled
  replay fail, that every unassigned job be an explicit hole and that a
  separate verifier accept the filled program.
* **Legacy comparison** is a single preserved M2 script. We require
  exactly the four implicit postconditions of that script under the
  common simplifier profile and replay its answers separately.
* **Compiled and lowered, rejected by the planner** is a negative
  control. Both the planner and replay must reject the fixed program
  for the recorded reason.
* **Replayed as a logical theorem, rejected as a runtime trace** checks
  an existence proof from public contracts and tests that the same
  program and evidence cannot certify the operand of a Rust return.
* **Layout draft** means rustfmt can parse the file. Nothing about
  elaboration or validity follows. A procedural macro accepting a token
  stream would be particularly weak evidence here.

After building the project, `lake env python3 scripts/styles.py` checks
the files and excerpts. Use `python3 scripts/styles.py --render` to update
the excerpts after editing source. See [the signature semantics](../docs/signatures.md)
and [the earlier syntax](../crates/examples/src/core.rs).

## Why these comparisons

[Harrison, Proof Style §2](https://www.cl.cam.ac.uk/~jrh13/papers/style_lncs.pdf)
lists automation, control and presentation as distinct criteria. That
motivates keeping separate experimental pairs. The intermediate and final
statement roles in [Programming and Proving in Isabelle §4](https://isabelle.in.tum.de/doc/prog-prove.pdf)
suggest asking when a typed binding earns its name. A local proof should
expose only its conclusion, a design question illustrated by
[Verus's scoped assertions](https://verus-lang.github.io/verus/guide/assert_by.html)
and [Leino's comparison of calculations and separate assertions](https://leino.science/papers/krml276.html).

For long terms, compare [Lean's calculational proofs §4.3](https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/)
and [Agda's library v2.0, Data.List.Properties](https://agda.github.io/agda-stdlib/v2.0/Data.List.Properties.html).
The Agda example uses a different algorithmic decomposition. What we
borrow for this experiment is the placement of a reason beside the
change. [Acorn's multi-step example](https://acornprover.org/docs/tutorial/multi-step-proofs/)
suggests an independent question. Which intermediate propositions should
remain in the source even if a solver could close the whole goal?
Here we preserve every written row and every local assertion.
