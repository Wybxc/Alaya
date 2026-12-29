# The equations behind a reversal

A reversal loop moves one item per iteration. The interesting equation
is `rev(a :: done) ++ rest = rev(done) ++ (a :: rest)`. How much of
its justification should a reader need to reconstruct?

Use lists of arbitrary items. The defining equations are available for
computation in either direction.

```text
[]        ++ ys = ys               rev([])      = []
(a :: xs) ++ ys = a :: (xs ++ ys)  rev(a :: xs) = rev(xs) ++ [a]
```

## Regroup a concatenation

```text
append_assoc(xs, ys, zs)
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs)

    match xs
        [] => both sides compute to ys ++ zs
        a :: tail =>
            let ih = append_assoc(tail, ys, zs)
            show (xs ++ ys) ++ zs
               = a :: ((tail ++ ys) ++ zs)    by computation
               = a :: (tail ++ (ys ++ zs))    by ih
               = xs ++ (ys ++ zs)             by computation
```

The only inductive step happens under a constructor. It is enough to
name the equation that justifies the change. A reader can see both
endpoints without reconstructing a chain of congruence applications.

**Try a change.** Invoke `append_assoc(xs,ys,zs)` at the recursive line.
It has exactly the desired conclusion. It gives no smaller instance on
which the argument can depend.

## Explain one iteration in two ways

Here is an explicit construction. `unroll` and `pack` are equations
obtained from the definitions above. Transitivity takes adjacent
equalities in the order shown.

```text
move_one(done, a, rest)
    rev(a :: done) ++ rest = rev(done) ++ (a :: rest)

    let unroll : rev(a :: done) ++ rest = (rev(done) ++ [a]) ++ rest
        by computation
    let regroup = append_assoc(rev(done), [a], rest)
    let pack : rev(done) ++ ([a] ++ rest) = rev(done) ++ (a :: rest)
        by computation
    return trans(unroll, trans(regroup, pack))
```

The same argument can give the destination and the only noncomputational
fact the author wants to use.

```text
move_one(done, a, rest)
    let regroup = append_assoc(rev(done), [a], rest)
    show rev(a :: done) ++ rest = rev(done) ++ (a :: rest)
        using regroup and computation
```

A design should let a reader expand just this step. The second version
still identifies the direction of the change and the lemma doing the
work. An unrestricted search for the theorem itself would obscure both.

**Try a change.** Replace `a :: rest` with `rest ++ [a]`. With `done = []`,
`a = 1` and `rest = [2]` the two sides become `[1,2]` and `[2,1]`.

## Read the answer at loop exit

The loop will finish with `xs = rev(done)`. To conclude `done = rev(xs)`
we need involution. First prove two supporting lemmas.

```text
append_nil(xs)
    xs ++ [] = xs
    match xs
        [] => by computation
        a :: tail => by append_nil(tail) under the constructor

reverse_append(xs, ys)
    rev(xs ++ ys) = rev(ys) ++ rev(xs)

    match xs
        [] => by symmetry of append_nil(rev(ys)) and computation
        a :: tail =>
            let ih = reverse_append(tail, ys)
            show rev(xs ++ ys)
               = rev(tail ++ ys) ++ [a]          by computation
               = (rev(ys) ++ rev(tail)) ++ [a]   by ih
               = rev(ys) ++ (rev(tail) ++ [a])   by append_assoc
               = rev(ys) ++ rev(xs)              by computation

involution(xs)
    rev(rev(xs)) = xs

    match xs
        [] => by computation
        a :: tail =>
            let ih = involution(tail)
            show rev(rev(xs))
               = rev(rev(tail) ++ [a])   by computation
               = rev([a]) ++ rev(rev(tail))   by reverse_append
               = a :: tail   by ih and computation
```

**Try a change.** Justify `xs ++ [] = xs` by computation with an
unknown `xs`. The equations inspect the left list. This step requires
an argument even though `[] ++ xs = xs` computes immediately.

The [program proof](reverse.md) uses `move_one` on the back edge and
`append_nil` and `involution` at exit. None of these lemmas presumes
a representation of lists in memory.
