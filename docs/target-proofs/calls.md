# Call an unknown implementation twice

A counter library exposes a function that tries to advance a counter.
A client wants to report the number of successful advances in two
attempts. It knows neither the representation nor when the counter
will refuse an attempt.

The [executable version](../../examples/proof-mode/examples/operations.rs)
uses a byte bounded by one for the return value. It checks both actual
calls under a public operation contract and tests two providers. The
[separate client](../../tests/differential/programs/Operations.lean)
quantifies over an arbitrary frame. Its field interpretation still
exposes a mutable byte. The abstract `C` below asks for more.

## The promise to the client

Let `C(c,n)` describe a counter at `c` with mathematical value `n`.
Let `bit(false) = 0` and `bit(true) = 1`. Require a proof of the
following total specification for the actual function argument `f`.

```text
Advance(f, C) =
    for every c and n,
        { C(c,n) }  f(c)  { b. C(c,n + bit(b)) }
```

The specification includes permission to carry an unrelated disjoint
assertion through the call. The client gets the assertion back when
the call returns. No callback state is hidden in a captured closure in
this example. A function pointer suffices.

## One client for every implementation

```text
twice(c: &mut Counter, f: fn(&mut Counter) -> bool) -> u8
    given advance : proof of Advance(f, C)
    requires C(c,n) ∗ R
    ensures  C(c,n + value(result)) ∗ R ∗ ⟦value(result) ≤ 2⟧

    let a = f(c)
    let b = f(c)
    proof {
        let total = bit(a) + bit(b)
        show total ≤ 2 by the two bounds on bit
        show (n + bit(a)) + bit(b) = n + total by associativity
    }
    return u8::from(a) + u8::from(b)
```

`value` interprets a machine byte as a natural number. As in the
[segment proof](segments.md#what-a-segment-owns), `⟦φ⟧` records a true
fact on the empty resource. The range proof occurs before the addition,
so it justifies both machine safety and the bound in the postcondition.

Here is the call reasoning a reader might ask to see. The two rows refer
to the two calls above. Expanding a proof must never execute a call again.

```text
at the first call, use advance at n
    for every returned a, retain C(c,n + bit(a)) ∗ R

at the second call, use advance at n + bit(a)
    for every returned b, retain C(c,(n + bit(a)) + bit(b)) ∗ R

on return, value(result) = bit(a) + bit(b)
    rewrite the counter index using the local equality
    return the counter, the original R and the bound
```

The same mathematical premise justifies both calls. Each continuation
receives the current counter. There is no rule deriving
`C(c,n) ⊢ C(c,n+1)`. Even a proof of `Advance` about another function
with the same Rust type would be insufficient.

## A concrete provider

Instantiate `C(c,n)` by exclusive ownership of a byte containing `n`.
This entails `0 ≤ n ≤ 255`. A provider can refuse precisely at saturation.

```text
tick(c: &mut u8) -> bool
    requires C(c,n)
    ensures  C(c,n + bit(result))

    if *c == 255 {
        proof { show n + bit(false) = n by computation }
        return false
    }

    proof { show n + 1 ≤ 255 using n ≤ 255 and n ≠ 255 }
    *c += 1
    return true
```

The successful store establishes the new byte assertion. For a caller
passing the first field of a pair, `R` can be the second field with its
original value. Substituting that instance in `twice` needs no knowledge
of the layout of `C` inside the generic proof.

**Try a change.** Promise `result = 2`. At `n = 254` the concrete
provider yields `true` then `false`. At `n = 255` it yields `false`
twice. Even a provider that always returns `false` satisfies the stated
interface. The generic caller cannot pick a convenient answer.

**Try another change.** Use the original `n` as the second call's input
index. After a first success the available assertion has index `n + 1`.
Reusing the proof of `Advance` does not restore the old counter.

## Change the operation and the frame

Consider a procedure with two arguments and a result-dependent promise.
For every old value `a`, replacing the contents of `x` by `v` returns
the old contents.

```text
Replace(f) = ∀ x a v. { slot(x,a) } f(x,v) { r. ⟦r = a⟧ ∗ slot(x,v) }

given Replace(f), slot(x,a) ∗ slot(y,b) ∗ R
let first  = f(x,0)       // first = a, retain slot(y,b) ∗ R
let second = f(y,first)   // second = b, retain slot(x,0) ∗ R
let last   = f(x,second)  // last = 0, retain slot(y,a) ∗ R
return first
show ⟦result = a⟧ ∗ slot(x,b) ∗ slot(y,a) ∗ R
```

The argument uses three instances of the same rule. Each instance
requires a fresh choice of the old value. The second and third calls
depend on the actual returns of their predecessors. Try changing the
third argument to `first` when `a ≠ b`.

A provider may promise a stronger result. Ask whether the client can
use it when the provider hides different auxiliary data. A proof of
substitution should explain how to choose the provider's auxiliary data
from the client's precondition and how to reconstruct the client's
postcondition for **every** permitted return. Requiring the two choices
of auxiliary data to have the same type would rule out useful providers.
