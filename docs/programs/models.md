# Type models and trait contracts

A Rust type can participate in multiple specifications. Choose the value
that its contracts can observe, describe any extra resource needed to own
it, then state each operation's guarantees on the relevant trait. Use
[`alaya::spec`](../../crates/alaya/src/spec) for these declarations.
The [contracts example](../../examples/contracts) consumes the runtime
crates. The [type-specific projection](../../experiments/expression-transforms/programs/expressions/src/model.rs)
lives with its type behind the `spec` feature. An ordinary runtime build
needs none of these macros.

## Which declaration should I write?

| Question | Rust declaration | Independent check |
| --- | --- | --- |
| What mathematical value does a contract see? | [`impl Model` and `type Value`](../../crates/alaya/src/spec/instances.rs) | [Expression interpreter and representation theorem](../../tests/differential/compiler/lean/CompilerTest/Value.lean) |
| How can a client use a private integer field? | [A counter and two free functions](../../examples/getting-started/examples/counter.rs) | [Typed integer projection](../../crates/svr-rustc/src/spec/model.rs) and [pure program semantics](pure.md) |
| What permission does a non-structural value carry? | [`impl Ownable` and `#[predicate] fn own`](../../crates/alaya/src/spec/instances.rs) | [Loan authority and release](../../tests/differential/compiler/lean/CompilerTest/Borrow.lean) |
| What can a generic caller rely on? | [`#[alaya::model] trait` with `#[ghost]` members and `#[ensures]`](../../examples/contracts/src/selectors.rs) | [Trait selection](../../tests/differential/compiler/lean/CompilerTest/Selection.lean) and [the caller rule](../../tests/differential/compiler/lean/CompilerTest/Contract.lean) |
| What law must every order prove? | [`#[law] fn transitive`](../../examples/getting-started/examples/ordered.rs) | [Concrete trait obligations](../../Alaya/Language/Linking/Instance.lean) and [program applications](../../Svr/Verification/Evidence.lean) |
| Which implementation supplies the observation? | [`#[alaya::model] impl`](../../examples/contracts/src/selectors.rs) | [Safe](../../tests/integration/borrowing/proofs/SafeProvider.lean), [raw](../../tests/integration/borrowing/proofs/RawProvider.lean) and [by-value](../../tests/integration/limits/proofs/LimitProvider.lean) providers |

## Associated laws

A mathematical trait fixes the statement of a theorem and leaves the
interpretation of its ghost members to each implementation. In the
[ordering example](../../examples/getting-started/examples/ordered.rs) the proof
of transitivity depends on the direction of the order.

```rust
use alaya::spec::math::{Int, Prop};

#[alaya::model]
pub trait Ordered {
    type Value;

    #[ghost]
    fn le(a: Self::Value, b: Self::Value) -> Prop;

    #[law]
    fn transitive(
        a: Self::Value, b: Self::Value, c: Self::Value,
        ab: proof!(Self::le(a, b)), bc: proof!(Self::le(b, c)),
    ) -> proof!(Self::le(a, c));
}

pub struct Descending;

#[alaya::model]
impl Ordered for Descending {
    type Value = Int;

    #[ghost]
    fn le(a: Self::Value, b: Self::Value) -> Prop { b <= a }

    #[law]
    fn transitive(
        x: Self::Value, y: Self::Value, z: Self::Value,
        xy: proof!(Self::le(x, y)), yz: proof!(Self::le(y, z)),
    ) -> proof!(Self::le(x, z)) {
        Int::le_trans(yz, xy)
    }
}
```

Here `xy` means `y <= x` and `yz` means `z <= y`. The reversed order of
the two proof arguments is essential. The implementation can rename
binders. It must prove the trait's statement after substitution of
`Self::Value` and the selected ghost definitions. Replacing the conclusion
with `Self::le(x, x)` and proving it by reflexivity fails this check.

```sh
cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example ordered --no-search --deny-unverified
```

The driver collects the trait signature and the implementation separately
from rustc, including when they live in different crates. Lean checks the
full set of obligations and replays the ordinary proof programs. If a law
specializes to an existing rule of the same type, a direct explicit
application of that rule may fill the member. Search cannot choose this
shortcut. Independent proof goals retain their check against aliases.

Use the same qualified paths in a [pure program](pure.md#apply-an-associated-law).
For example, `#[requires(<Descending as Ordered>::le(a, b))]` inserts
the selected proposition into the precondition. To use its transitivity
proof, write `#[using(<Descending as Ordered>::transitive(a, b, c))]`.
The program boundary currently supports `Int` predicates and laws.

A mathematical trait can currently contain `type Value`, ghost
functions and required laws. Implement it for a concrete named local type
with `Value` set to `Int` or `Nat`. Generic implementations, default law
bodies and mixed executable methods are outside this fragment.
The [method contracts below](#put-guarantees-on-a-trait) use separate runtime and
ownership interpretations.

## Model a value

Import `alaya::spec::{Model, math, model}`. This is the built-in
implementation for signed 64-bit values.

```rust
impl Model for i64 {
    type Value = math::Int;

    #[model]
    fn model(self) -> Self::Value {
        int(self)
    }
}
```

A program can also introduce a sort interpreted by its Lean catalog.
[Expressions](../../experiments/expression-transforms/programs/expressions/src/model.rs) supplies a constant
descriptor for its type. This keeps the type name and its mathematical
interpretation explicit.

```rust
use alaya::spec::{Shape, math::Sort};

pub enum ExprValue {}

impl Sort for ExprValue {
    const SHAPE: Shape = Shape::Named("expr");
}
```

An `impl Model for Expr` then chooses `type Value = ExprValue;`.
The associated type is resolved by rustc. The macro consumes the ghost
function and emits a projection description. There is no runtime function
that returns a mathematical integer. Structural enum projections use
`match self`. Each arm maps a Rust constructor to a constructor of
`Self::Value`, applying `.model()` to each field once in order. A discarded
Rust match checks the actual constructor names, arities, field model bounds
and exhaustiveness. The logical constructor names still need verification.

In the expression example, `Box<Expr>` has the same mathematical value as
`Expr`. Its ownership predicate transfers the contents of one owned box.
The [interpreter](../../tests/differential/compiler/lean/CompilerTest/Value.lean) reads the constructor table
selected by Rust. `interpreted` proves its meaning for every tree and
`valid_iff` proves that its image is exactly the existing validity predicate
on a 64-bit target. [Both visitors](../../tests/differential/compiler/lean/CompilerTest/Visitors.lean) use this
equivalence on the inputs and actual execution outputs.

## Expose a private integer field

Use `impl Model` on a non-generic struct with a single signed integer
field and no destructor. The field can be private. The model of the
wrapper is the mathematical value of its field.

```rust
use alaya::spec::{Model, math::Int};
use alaya::model;

pub struct Counter(i32);

impl Model for Counter {
    type Value = Int;

    #[model]
    fn model(self) -> Self::Value {
        self.0.model()
    }
}

#[alaya::requires(n.model() < i32::MAX.model())]
#[alaya::ensures(result.model() == n.model() + 1)]
pub fn tick(n: Counter) -> Counter {
    Counter(n.0 + 1)
}
```

For a named field write `self.count.model()`. The macro generates an
exhaustive Rust pattern and checks the field's associated mathematical
type. A second field or an incompatible sort fails compilation. The
[driver](../../crates/svr-rustc/src/spec/model.rs) resolves the ghost
method and the selected `Model::VIEW` constant through rustc, including
across a crate boundary. It rejects an ordinary method of the same name.
A valid model of this form appears as `"interpretation": "integer-newtype"`
in `cargo alaya inspect`.

The [counter example](../../examples/getting-started/examples/counter.rs) expresses
the guarantee using a shared `#[logic]` predicate. Its client calls
`tick` twice and proves the combined effect without mentioning the field.

```sh
cargo alaya build --manifest-path examples/getting-started/Cargo.toml --example counter --release --no-search
```

In a [pure contract](pure.md), `.model()` also works on signed integer
primitives. Rust uses `i128` for typechecking these ghost expressions.
Use `x.model()` on both sides when comparing a model to a machine integer
of another width. Lean interprets the operations over mathematical
integers. Every executable write must still fit the original machine
type. This interpretation contains no permission to open a loan or
assume additional invariants on the integer.

## Model a loan

```rust
impl<T: Model> Ownable for &mut T {
    #[predicate]
    fn own(self, value: Self::Value) {
        exclusive(self, value.entry, value.on_release)
    }
}
```

The associated `Model::Value` for `&mut T` is `math::Loan<T::Value>`.
During a reborrow, the field and parent share one exclusive authority.
A live view gives the entry value and facts quantified over legal endings.
`release_actual` connects a sealed execution to the final field and pair.
`release_unique` makes the result unique for that execution.
`no_fixed_final` proves that the same starting loan admits different
endings, since a client can choose the write later. The macro cannot
produce a future value or an ownership token.

## Put guarantees on a trait

The [selector package](../../examples/contracts/src/selectors.rs) gives
both implementations the same public contract.

```rust
type Pair = (i32, i32);

#[alaya::model]
pub trait Select {
    #[ghost]
    fn accepts(x: Int, y: Int, chosen: Int) -> Prop;

    #[ensures(field_of(result, p))]
    #[ensures(Self::accepts(p.entry.0, p.entry.1, result.entry))]
    fn select(p: &mut Pair) -> &mut i32;
}
```

The two clauses describe the returned place and the value at entry.
The implementation provides a meaning for `accepts` and forwards the
original operands to a named runtime function. The trait owns the
postconditions. The [macro](../../crates/alaya-macros/src/spec/specification.rs)
rejects implementations that add their own clauses.

* `First` requires the chosen value to equal the left input. On ties the
  trait promise alone does not identify a side. The underlying `first`
  function separately proves that it returns the left place.
* `Larger` requires the value to bound both inputs. The field guarantee
  implies it is one of them, so the client can use `maximum`. Safe and raw
  providers choose different sides on ties. Both prove this contract.
* `Larger` also implements `Combine`. Its two-argument `accepts` is applied
  separately to each operand. The runtime result is an `i32` returned by
  `limits::maximum`. This trait gives no permission to mutate a field.

Rust checks each ghost member's signature. Alaya's mathematical front end
elaborates member and clause syntax during expansion. The test probe
compares the [dispatch table](../../tests/differential/compiler/fixtures/dispatch.json) from the
actual implementation body. The macro cannot nominate a function. Lean checks the trait,
implementation, member, result kind and callee identities and interprets the
definitions with [`Library.interpret`](../../Alaya/Spec/Definition.lean).
The interpreter checks declarations in dependency order. The provider still
has to establish the resulting formula for its actual execution. Changing
the target, confusing the two traits or supplying the first-field provider
under the maximum contract is rejected.

## Check a change

```sh
cargo run --manifest-path tests/Cargo.toml --locked -p compiler-probe -- contracts
cargo alaya inspect --manifest-path examples/contracts/Cargo.toml --lib -F raw
cargo xtask extract
```

The first command compares the selected trait calls with their reviewed
contracts. The second prints the public compiler report for the raw provider.
`cargo xtask extract` also reads a [separate registry](../../tests/differential/compiler/registry/src/lib.rs)
and compares each field's declared input type, resolved mathematical type
and constant projections with independently serialized Rust values. It
checks both provider configurations. To inspect the serializer's output, run

```sh
cargo run --manifest-path tests/Cargo.toml --locked -p model-export -- models
cargo run --manifest-path tests/Cargo.toml --locked -p model-export -- selectors
```

The extraction check compares fresh declarations against the reviewed
[models](../../tests/differential/compiler/fixtures/models.json) and [methods](../../tests/differential/compiler/fixtures/selectors.json).
After a deliberate change, redirect the two individual commands into those
files, inspect the changes and rerun the checks. Lake tracks each input.
The [compiler adapter](compiler.md) resolves each field's original Rust type,
associated sort and actual forwarders under both configurations.
The [generic Rust client](../../tests/integration/borrowing/trait_client.rs) runs under
both borrow providers during `core`. The `links` group also checks the
by-value contract across the three library snapshots.

## Scope and design references

This is a checked fragment. Supported structural projections are signed
integers, indices, pairs, owned boxes, expression constructors and loans.
The current method interpreters handle a field of `&mut (i32, i32)` and a
binary `i32` operation. Executable method bodies in `#[alaya::model] impl` are direct forwarding
calls. A new sort or execution shape needs its own interpretation and
provider proof. The trait front end is an untrusted producer, just like
the ordinary proof macro. The Lean theorems concern the checked declarations
and the linked runtime fragments. They do not verify rustc or arbitrary
Rust traits.

The separation between ordinary models and resource definitions follows
[Rattle's marker traits](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/library/core/src/marker.rt#L94-L110).
Its [Score example](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/impl_trait/cards/src/lib.rt#L6-L38)
and [trait method rules](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/proving/statements/README.md#L193-L201)
motivate the shared clause and implementation-specific ghost members.
The associated type and ownership predicate draw on
[Gillian-Rust's prophecy-enabled Ownable](https://github.com/GillianPlatform/gillian-rust/blob/83d739e83034d71162fb66b569041cf301123df7/gilogic/src/prophecies.rs#L15-L21).
SVR uses its own restricted Rust syntax and release semantics.
