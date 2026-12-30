# Target proof corpus

**Start with [joining two list segments](segments.md#join-two-segments).**
Read the argument as a reviewer who cannot inspect an interactive goal.
Can you see why the recursive call is legal, where the equality comes
from, and why the first cell is still available at the end?

These are proposed proofs for Alaya. The blocks mix mathematical
notation, Rust and prose. They are design material. Spelling, the
division of work between libraries and the language, and the relationship
between logics are all open. These pages contain no runnable examples,
compiler inputs or required theorem names.

## Read a proof

| Question | Argument | Change to try |
| --- | --- | --- |
| How much justification does an equation need? | [Two accounts of one reversal step](lists.md) | Invoke the theorem on the unchanged input. |
| Which uses of a name are compatible? | [A wand, a reusable theorem and two branches](resources.md) | Turn alternative proofs into two simultaneous outputs. |
| Can induction, equality and spatial reasoning stay together? | [Join, split and refocus a list](segments.md) | Return both the prefix and the right to rebuild. |
| What should the verifier infer from ownership? | [Reverse the original nodes](reverse.md) with boxes or an indexed slice | Lose a link while keeping the list equation. |
| How does a caller use a higher-order contract? | [Advance a counter or exchange two cells](calls.md) | Assume both calls succeed. |
| What authorizes recovery of a field? | [Reborrow and return a changed byte](restoration.md) | Close the loan at the old value. |
| Where must an effect be visible? | [A single winner under concurrency](once.md) | Replace an atomic step by a load and a store. |

## Test the first design against a new problem

1. [Update an indexed counter](indexed.md) combines a user-defined list
   predicate, recursive calls and an abstract operation with a variable
   result. It puts two equal-valued counters at different positions.
2. [Change the logic](other-logics.md) tries ordered traces and sets of
   possible outcomes. A useful design must explain both why some swaps
   are invalid and why some overlapping witnesses are valid.

Read the [comparison](review.md) after trying these problems. It records
what changed when a candidate explanation failed.

## How to use this collection

Pick a proof and its proposed change. Write the proof as you would like
a colleague to read it. Keep the statement, assumptions and effect of
the change visible. A concise version can omit a step if a reader can
ask for its justification without changing the argument.

When comparing two designs, check whether both can express the successful
argument, locate the first unsupported step of the changed argument, and
explain why it fails. Sometimes the theorem remains true while the
particular argument fails. Sometimes the change is valid in another
logic. Record that distinction before proposing a common rule.

Keep a new proof here even if its first spelling is impossible to parse.
If it becomes executable, give it an independent downstream project or
an ordinary test and compare it to the original. Proofs should continue
to work after renaming the predicates, changing the data or moving the
library. No tool should need a list of cases from these pages.
