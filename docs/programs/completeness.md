# What source replay guarantees

Fix an interpreted library, local context, well-formed representable pure
signature and ordered permissions. Given a compiled Alaya derivation for
that specification, the [source theorem](../../Alaya/Language/Metatheory/Surface/Function.lean)
constructs a canonical Rust function. Its independent reader recovers
the signature and proof, and checks a proposed lowering against them.
The direct plan uses the original derivation without search. The
[acceptance theorem](../../Alaya/Language/Metatheory/Acceptance.lean)
spells out the remaining conditions for publication. Both public results
are in the [downstream axiom audit](../../tests/lean/CheckAxioms.lean).

The construction uses `by_contract!` as the entire function body. Its
explicit certificate records scopes, prior references, instruction order
and the concluding node. The [end-to-end cases](../../tests/integration/language/derivations.py)
start with independent decks of assumptions and proof instructions.
They check the generated Rust, compare the recovered certificate and
reject changes to the statement, scope or permission list.

## What ordinary authoring checks

The proof-module parser is an untrusted producer of an Alaya proof program.
The checker derives and accounts for every required step of that program.
It checks assertions, local calls, all branches and the final assembly,
including unused assertions. In SVR the authored files are re-elaborated
by [books.py](../../tests/integration/laws/books.py) and the installed theorems additionally
specify their expected statements independently. The canonical evidence
reader checks a fixed program against the supplied evidence text.

Ordinary proof expressions alone have no general completeness claim.
Omitted arguments may be ambiguous. A solver may fail. The no-search
examples state exactly which uses succeed without it. A change to the
ordinary parser can still change the proposed program. The independent
canonical reader covers its own source subset.

## Logical and executable results

A proof of `exists!(x: A, r(x))` can return an existing package without
any available value of type `A`. A caller may unpack it only in a scope
that is valid for any satisfying witness. The same principle allows a
disjunction to pass through without choosing a side.

For a Rust call, the [trace checker](../../Svr/Link/Trace.lean) also requires
the callee, operands and actual returned value. The [logical control](../../tests/integration/limits/LogicalClient.lean)
proves the same relation that the runtime linker rejects when the return
operand is missing. [Resource transfer](../../tests/integration/borrowing/lean/BorrowTest/Resource/Effect.lean) has its
own execution obligations. The pure construction covers neither arbitrary
Rust execution nor the resource semantics.
