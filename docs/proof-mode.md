# An Iris-style proof mode for Alaya

Use a proof module to establish a reusable entailment between assertions.
Use `proof!` inside an executable Rust function to prove a local condition
or to select the fields lent to a particular call. Ordinary Rust functions
are verified by default. Both forms of proof are optional.

The [target proofs](target-proofs/README.md) explore how these arguments
could read with more of the bookkeeping inferred. See the [comparison
with current support](styles.md#target-proofs-and-current-support)
before trying the design sketches in a project.

Run the [example package](../examples/proof-mode) from the repository root.

```sh
cargo alaya build --manifest-path examples/proof-mode/Cargo.toml --all-targets --no-search --deny-unverified --locked
```

## Keep one resource while using another

Select the built-in `bi` interpretation in the proof library's `Cargo.toml`.
The library needs the [`alaya` dependency](compiler.md#a-separate-cargo-target)
with the `language` feature. The standard profile stays available to
mathematical libraries.

```toml
[package.metadata.alaya.logic]
profile = "bi"
```

Here is a complete module. Given a way to turn `p` into `q`, it preserves
an unrelated `r`. The theorem works in every Noel BI, including the
assertion logic of an SVR program.

```rust
#[alaya::module]
pub mod resources {
    pub fn map_frame(
        p: IProp,
        q: IProp,
        r: IProp,
        step: proof!(entails(p, q)),
    ) -> proof!(entails(sep(p, r), sep(q, r))) {
        let (hp, hr) = intro();
        let hq = apply(step, hp);
        frame(hq, hr)
    }
}
```

`IProp` is the type of assertions. `entails(p, q)` is a mathematical
proposition. `sep(p, r)` means that separate resources satisfy the two
assertions. The ordinary premise `step` is reusable. The names `hp` and
`hr` refer to particular **occurrences** in the current spatial context.
Applying `step` consumes `hp`. A second use is an error even if another
occurrence happens to have the same predicate or observed value.

Replace `frame(hq, hr)` with `_` to inspect the remaining goal. The hole
stops elaboration and reports the context.

```text
facts [step: entails(p, q)], spatial [hq: q, hr: r] ⊢ sep(q, r)
```

### Local evidence and spatial occurrences

An expression `|(hp, hr)| { ... }` at type `proof!(entails(sep(p,r),q))`
introduces the two input occurrences and must account for both on every
successful path to `q`. It can be the result of a match arm, the right
side of a typed mathematical binding or an argument to a theorem.
The same closure notation at a universal or implicational goal introduces
an ordinary variable or a reusable premise. `let pattern = intro();`
abbreviates a closure over the rest of the block.

A name keeps
a group together. A tuple opens a separating conjunction. Use `(a, b, c)`
for `sep(a, sep(b, c))` or `((a, b), c)` for `sep(sep(a, b), c)`.
The empty tuple denotes the unit `emp()`. Grouping inputs follows the
same convention.

| Expression | Effect |
| --- | --- |
| `let (a, b) = destruct(h);` | Open the product stored in `h`. |
| `let out = apply(step, h);` | Use a reusable entailment, a local or imported theorem application, or an owned wand. A wand `wand(p, q)` is consumed along with its input. |
| `let t = theorem(x);` | Bind reusable evidence. The argument may depend on an opened witness. |
| `let h = unfold(part);` or `fold(proof)` | Use a checked constructor equation on an input or on the goal. |
| `let out = rewrite(eq, part);` or `rewrite(eq, proof)` | Rewrite from left to right using a checked mathematical equality. |
| `empty_by(fact)` | Establish `empty(φ)` from a proof of `φ` on the unit resource. `learn` on this assertion consumes it. |
| `let h = intro_wand();` | Prove `wand(p, q)` by adding `h` for `p` and proving `q`. |
| `split(h, left, right)` | Prove a separating goal. The first subproof gets exactly the selected occurrences, the second gets the rest. Either subproof can be a block. |
| `cases(h, \|a\| left, \|b\| right)` | Eliminate `either(p, q)`. Both alternatives must prove the same conclusion. Only the remaining incoming context is shared. |
| `let hp = embed(fact);` | Introduce `pure(φ)` from a checked proof of `φ`. |
| `let fact = learn(hp);` | Use the mathematical fact carried by `pure(φ)`. The original assertion remains in the spatial context. |
| `let v = intro_forall();` | Prove `all_of(f)` for a fresh arbitrary value `v`. |
| `let hv = specialize(h, v);` | Consume `all_of(f)` and obtain `f(v)`. |
| `let (v, hv) = unpack(h);` | Open `some_of(f)` with a scoped value and an occurrence of `f(v)`. |
| `let (v, h, k) = unfold(p);` | Bind a witness and the two components of its separating conjunction directly. The same pattern works on the output of `apply`. |
| `witness(v, proof)` | Establish `some_of(f)` by proving `f(v)`. |
| `exact(h)` | Close with this occurrence or product of occurrences. |
| `frame()` or `frame(hq, hr)` | Match the conclusion using all or selected occurrences, reordering and regrouping them as necessary. |

Every non-unit resource must be accounted for. In a general BI, the
checker cannot silently forget an unused assertion or turn one occurrence
into two. The [`copy_with` proof](../examples/proof-mode/src/lib.rs)
shows how explicit evidence of `entails(p, sep(p, p))` justifies a copy.
A mathematical proof of equality between two integers never grants
ownership of a location containing either integer.

## Induct on data while keeping a frame

The [segment module](../examples/proof-mode/examples/segments.rs) defines
a predicate over any type of addresses, items and edge assertions. Its
three proofs join two segments, split at an existentially hidden address,
and reserve a prefix in a continuation accepting a new suffix.

A `#[logic]` definition may match one list argument with `Nil` and
`Cons(item, tail)`. Recursive applications must take `tail` at that position.
The other parameters may change. The definition expands to a typed
`List.recurse` term. `Eq::compute()` proves one head equation at a known
constructor. Use `fold` and `unfold` to transport mathematical evidence
along the equation, or to transport a single occurrence inside a BI
proof. Lean checks the equations, the changes of assertion and the
induction theorem separately.

For the empty segment, `empty(x == y)` means `pure(x == y) ∧ emp()`
using additive conjunction. This authorizes learning `x == y` and
discharging the empty resource together. Replacing it with `pure(x == y)`
leaves an occurrence that a general BI need not let us drop. In the
successor case, `let (next, first, rest) = unfold(left);` binds an
address as a mathematical variable and the two assertions as distinct
occurrences. The remaining argument `right` stays available in this
scope. `apply(ih, rest, right)` joins the tail and leaves the first cell
untouched. The final witness puts that same cell back. The address
cannot escape its scope. No read or write takes place in this proof.

## Return a field with its final value

The lender supplies the field and a restoration rule that works for
**every** final value. A ticket represents the permission required to
close the borrow. The following code goes inside a `bi` proof module.

```rust
    #[logic]
    fn during<V>(ticket: IProp, field: fn(V) -> IProp, owner: fn(V) -> IProp, value: V) -> IProp {
        sep(
            field(value),
            all_of(|z: V| wand(sep(ticket, field(z)), owner(z))),
        )
    }

    pub fn finish<V>(
        ticket: IProp,
        field: fn(V) -> IProp,
        owner: fn(V) -> IProp,
        value: V,
    ) -> proof!(entails(
        sep(ticket, during(ticket, field, owner, value)),
        owner(value)
    )) {
        let (end, current, restore) = intro();
        let close = specialize(restore, value);
        let owned = apply(close, (end, current));
        exact(owned)
    }
```

Choosing the old value while holding `field(new)` fails unless the
required input can be proved. A proof also cannot close the same loan
twice. The [`reborrow` proof](../examples/proof-mode/src/lib.rs) splits
off a child field. On return it uses the child's restoration rule at
the new value and retains the parent's restoration rule.

These are generic entailments. [An independent Lean check](../tests/integration/language/SpatialBook.lean)
compares their conclusions with [LifetimeLogic's borrow predicates](../LifetimeLogic/Noel/Borrow.lean).
It instantiates the Rust proofs to lend a real SVR field, perform a
physical store and recover the owner with the updated field. The actual
permission to end a Rust loan still comes from the checked schedule.

## Frame a Rust call

This executable example only needs the `spec` feature. It also works
without a mathematical proof module or the `bi` profile.

```rust
use alaya::proof;

#[alaya::requires(*x < u8::MAX)]
#[alaya::ensures(*x == old(*x) + 1)]
pub fn inc(x: &mut u8) {
    *x += 1;
}

#[alaya::requires(pair.0 < u8::MAX)]
#[alaya::ensures(pair.0 == old(pair.0) + 1 && pair.1 == old(pair.1) && result == pair.1)]
pub fn bump_left(pair: &mut (u8, u8)) -> u8 {
    proof! {
        let bound: proof!(pair.0 < 255) = auto();
        let (other, cell) = resources(pair.1, pair.0);
        let updated = apply_spec(inc, cell);
        frame(updated, other)
    }
    inc(&mut pair.0);
    pair.1
}
```

1. The first statement proves a mathematical bound in the current path.
   It uses the same [inline evidence](programs/pure.md#prove-a-condition-at-a-statement)
   as other assertions.
2. `resources` names distinct, visible, initialized scalar places.
   A name identifies a particular field. It does not freeze the value.
3. `apply_spec` identifies the function item resolved by rustc and
   consumes the fields lent to that actual call, in its argument layout
   order. The binding introduces one fresh name per lent field. It
   denotes ownership after the call, even for an unchanged value.
4. `frame` must restore every fresh result and retained occurrence exactly
   once. `frame()` selects all of them. SVR still checks the callee's
   precondition and the rest of the caller for every permitted result.
   Changing the last expression to `pair.0` violates the caller's contract.

The [`ends` example](../examples/proof-mode/examples/fields.rs) calls a
renamed function with two fields in reverse order. A same-named function
in another module cannot replace the resolved target.

### Scope of an inline script

The ownership part of a block consists of `resources`, one `apply_spec`
binding and a final `frame`. Named mathematical facts and assertions
may precede it. It targets the call terminator of the same MIR block.
Argument preparation can introduce temporary storage, reborrows,
unit assignments, no-ops and copies into fresh scalar arguments of
that call. The named locals must stay intact. An intervening write, a
different target or an incompatible field order fails verification.

This form handles scalar integer and boolean places, including supported
field projections and dereferences. It requires at least one lent field.
The names exist only in this script. The continuation receives the actual
callee postcondition and the restored frame. A later marker starts from
its own checked program point. Use a proof module to define arbitrary
predicates and reusable rules. An inline proof cannot change a lifetime,
waive termination or insert an executable call.

## Use one assertion at a contract, a loop and a statement

The [transfer example](../examples/proof-mode/examples/transfer.rs) moves
`n` units between two fields. The same assertion language describes the
initial state, the final state and what the loop must preserve. The
[proof module](../examples/proof-mode/src/lib.rs) proves `exchange` for
arbitrary assertions. The local proof uses it with the two actual fields.

```rust
use alaya::proof;
use proof_mode::resources as laws;

#[alaya::requires(sep(points_to(pair.0, 0), points_to(pair.1, n)))]
#[alaya::ensures(sep(points_to(pair.0, n), points_to(pair.1, 0)))]
#[allow(unused_variables)] // `n` is used only in ghost expressions.
pub fn transfer(pair: &mut (u8, u8), n: u8) {
    #[alaya::invariant(some_of(|done| sep(
        points_to(pair.0, done),
        points_to(pair.1, n - done)
    )))]
    #[alaya::decreases(pair.1)]
    while pair.1 > 0 {
        proof! {
            assert!(
                sep(points_to(pair.0, n - pair.1), own(pair.1)),
                laws::exchange(own(pair.1), points_to(pair.0, n - pair.1)),
            );
        }
        pair.0 += 1;
        pair.1 -= 1;
    }
}
```

The first field records how much has moved. At each test, including
the very first one, its current value supplies `done`. The second field
must then hold `n - done`. The test fails when that amount reaches zero,
so the first field must hold `n`. The two assignments change the cells.
The proof above them only changes the order in which we reason about them.

| Assertion | What must hold |
| --- | --- |
| `emp()` | The assertion needs no cells. |
| `pure(b)` | The scalar condition `b` holds. It claims no cells. |
| `own(x)` | The current context owns the initialized field `x`. |
| `points_to(x, v)` | It owns `x` and its current value equals `v`. |
| `sep(a, b, ...)` | All operands hold on disjoint fields. |
| `either(a, b)` | At least one alternative holds. Both must name the same set of fields. |
| `some_of(\|v\| sep(points_to(x, v), rest))` | The witness is the value in `x`. It can occur in mathematical expressions in `rest`. |

A witness can be nested but cannot serve as an address or be read
through `old`. At a public boundary, the cells must come from borrowed
fields. SVR keeps unmentioned fields in the frame. At a local assertion
or a loop, visible initialized scalar locals are also available subject
to the loan schedule. A by-value parameter such as `n` may appear in
the arithmetic of a contract. It supplies no public ownership.

For an automatic local check, write `proof!(points_to(pair.1, n - pair.0), auto());`.
An explicit rule such as `laws::exchange` must establish the requested
entailment with its arguments in the supplied order. The input and output
must cover the same fields. Both forms return ownership to the program
at that point. See [loop attributes](programs/pure.md#loops) for functions
without a contract.

### Use predicates over dynamically many resources

For a recursive predicate, start with the [predicate guide](programs/predicates.md).
[Reversal](../examples/proof-mode/examples/reverse.rs) uses a single
Alaya definition of a chain both at the function boundary and on
each side of the loop invariant. Each iteration consumes a proof of
the invariant and produces a continuation across an indexed write.
The execution rule resumes it with the actual updated cell.

A local `checkpoint!` selects a predicate at the current state. An
explicit rule has to justify the cut even when the predicate is already
available. Unselected cells stay with the rest of the computation.
The [replacement example](../examples/proof-mode/examples/replace.rs)
also gives a function pointer its own predicate contract. The caller
checks three uses without knowing which provider will supply the writes.

## Call an operation twice

In [the operation example](../examples/proof-mode/examples/operations.rs)
the parameter `attempt: fn(x: &mut u8) -> u8` carries its own
`#[requires(own(*x))]`, `#[ensures(points_to(*x, old(*x) + result))]`
and `#[ensures(result <= 1)]`. The function's outer contract macro
checks these in the callback's scope. `old(*x)` on the second call is
the cell returned by the first call. The returned byte tells the
caller how much changed. This suffices to prove that the sum fits and
that the final counter holds its initial value plus the sum.

Running `cargo alaya build` in a package containing just the client
produces a conditional spatial theorem. A caller passing `tick` or
`skip` must prove the supplied function accepts every promised input
and returns only promised outputs. A stronger postcondition is fine.
The [replay](../tests/differential/programs/Operations.lean) checks
both instantiations against the same client and runs both linked images.

The current translation handles safe monomorphic function pointers,
unique-origin copies and concrete function items as actual arguments.
An operation may take values or mutable loans. Escaping function
pointers, selection by a runtime branch, closures with captures and
callbacks that take further operation arguments need additional rules.

## Write a proof at a Rust statement

In [a local proof](../examples/proof-mode/examples/inline_proofs.rs)
the first assertion names an integer bound `room` from the function
precondition. `Int::next_le_of_lt(room)` supplies that evidence to a
theorem. The elaborator infers its integer parameters. A block can
introduce local facts and combine them using the same rules as a proof
module. `auto()` can use the surrounding path conditions. An explicit
proof must establish the written claim even when arithmetic alone
would be enough.

For field assertions `from((p = own(x), q = own(y)), |(a,b)| (b,a))`
gives names to the input assertions and their occurrences separately.
The subproof works for arbitrary `p` and `q`. SVR checks the result
against the field view at the marker, including disjointness, access
and restoration. A spatial occurrence cannot become a reusable
mathematical premise.

## How replay works

* The [Rust elaborator](../crates/alaya-elab/src/language/evidence/parse/spatial.rs)
  lowers each proof to ordinary Alaya evidence. The [notation pass](../crates/alaya-elab/src/language/notation.rs)
  adds a carrier type and a `BI<IProp>` argument to a shorthand signature.
  For example, transforming `p` while keeping `r` needs a proof of
  `sep(p, r) ⊢ sep(q, r)`, obtained by monotonicity and reflexivity.
  The tree of names only guides construction of this proof.
* The [host interpretation](../Alaya/BI/Basis.lean) binds the
  connectives and rules to Noel and Jingle. A host can designate a native
  logical inference by ID and theorem name. This lets a library state
  reflexivity itself. Rule permissions and kernel checking still apply.
  An imported alias cannot acquire that status from the proof archive.
* [Spatial evidence](../Svr/Verification/Evidence.lean) instantiates
  exported BI proofs at the [meaning of each assertion](../Svr/Logic/Program/View.lean).
  A [checkpoint](../Svr/Logic/Program/Checkpoint.lean) exposes the requested
  fields and restores them to the execution guard. The [same composition
  rules](../Alaya/BI/Logic.lean) keep the rest of the caller's resources
  available for the continuation.
* [General predicates](../Svr/Verification/Assertions/Predicates.lean)
  use the checked interpretation of an exported Alaya definition.
  [Their loop and call rules](../Svr/VC/Spatial.lean) produce premises
  in the same BI for an actual CFG row. [Mathematical cuts](../Svr/Verification/Assertions/Inline.lean)
  use the same local theorem signatures and snapshot checks as fixed fields.
* Inline proofs travel as [annotations](../crates/svr-ir/src/annotation.rs)
  outside the executable CFG. [Linking](../crates/svr-ir/src/linking.rs)
  compares the Rust definition identity before selecting an import slot.
  [Inspection](../Svr/VC/Inspect.lean) checks that slot and resolves the
  places again after argument preparation. The [frame rule](../Svr/Logic/Program/Frame.lean)
  exchanges the execution guard for a weaker guard and the actual
  retained ownership. It collects that ownership on return. The
  [call rule](../Svr/Logic/Program/Call.lean) reinstalls the provider's
  returned fields and resumes the caller.
* Lean clients can also use Carol's `wp_apply` with generated spatial
  contracts. [Two consecutive calls](../tests/differential/programs/Inline.lean)
  demonstrate how `twp` carries an arbitrary frame through both calls.

A Rust library can package proofs as [exported theorems](modules.md).
An outer Rust macro can also generate a whole module or `proof!` block.
The [downstream test](../tests/integration/language/spatial.py) generates
a client that imports and applies `map_frame`. Macros inside already
captured proof tokens need explicit proof-language support. New meanings
for primitive assertions belong to the host interpretation.
