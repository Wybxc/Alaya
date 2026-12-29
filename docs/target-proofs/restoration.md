# Restore a parent with the final value

A parent lends a field. A child takes a narrower view of that field,
changes it and returns it. What does the owner recover, and what
actually authorizes each return?

## An argument independent of any program

Let `Field(v)` and `Owner(v)` be assertions indexed by a value. Let
`End` be a separate permission needed to close this loan. Use the
following abbreviation in a commutative BI.

```text
During(End, Field, Owner, v) =
    Field(v) ∗ (∀ w. (End ∗ Field(w)) −∗ Owner(w))
```

The owner index describes the **final** value. No law yet provides
`End`. The first proof assumes the caller has obtained it.

```text
finish(v)
    End ∗ During(End, Field, Owner, v) ⊢ Owner(v)

    assume (permission, (current, restore))
    let close = restore at v
    show Owner(v) by apply(close, permission, current)
```

Now let `Parent(v) = During(Pend, Field, Owner, v)`. The library can
focus the current field on a child view if it supplies the premise
below. The prefix of the parent that is needed later stays in its
restoration rule.

```text
reborrow(v, focus : proof of Field(v) ⊢ During(Cend, Part, Field, v))
    Parent(v) ⊢ During(Cend, Part, Parent, v)

    assume (field, restore_parent)
    let (part, restore_child) = apply(focus, field)

    let resume_parent = proof
        for arbitrary w
        given (permission, changed) : Cend ∗ Part(w)
        let returned = apply(restore_child at w, permission, changed)
        show Parent(w) by (returned, restore_parent)

    show During(Cend, Part, Parent, v) by (part, resume_parent)
```

The child may return any `w` for which it can supply `Part(w)`.
The proof carries both restoration rules into `resume_parent`. It
cannot offer a second independent way to close the original parent.

## What changes when a program writes

Take `Owner(w)` to be a pair whose first byte is `w` and whose second
byte is the original `s`. Take the parent and child views to give
exclusive access to the first byte. The loan rules for this program
must justify the initial focus, the reborrow and the two distinct end
permissions. The abstract theorems above are conditional on those inputs.

```text
replace_first(pair: &mut (u8,u8), new: u8)
    requires Owner(old)
    ensures  Owner(new)

    let parent = &mut pair.0
    let child = &mut *parent
    *child = new

    proof {
        at the end of the child loan
            show Parent(new) by finish(new) with the child permission
        at the end of the parent loan
            show Owner(new) by finish(new) with the parent permission
    }
```

These two program references belong to executable Rust. The proof
refers to the checked loan events, which can occur at distinct points
or in order at a shared point. At the store, the program logic must
first establish `Part(new)`. At each return, the proof must still supply
the exact assertion required by its restoration rule. A short form
could omit both applications when they follow uniquely.

**Try a change.** Start with `(4,9)` and write `7`. Specializing the
child restoration rule at `4` demands `Part(4)`, while the store supplied
`Part(7)`. Ending the scope cannot prove the missing equality.

**Try another change.** Close the parent before the child. Even given
a parent permission, the caller still needs `Field(7)` and the parent
restoration rule. They become available together only after the child
returns. A real loan schedule must independently permit that order.
