# Explicit proof function signatures

## Roles and staging

Inside `#[svr_proof::module]`, a function with an explicit evidence
result is a pure proof program. Its ordinary arguments are mathematical
values. The types `Proof` and `Exists` belong to the staged grammar.
Rust parses the signatures, patterns and expressions. The outer macro
keeps the source as host input before Rust type checking. This design
requires neither const evaluation of a proposition nor a dependent Rust
ABI. Runtime Rust contracts keep their preconditions and postconditions.
A runtime return still requires execution evidence.

```rust
pub fn trans<A>(a: A, b: A, c: A, ab: Proof<{ a == b }>, bc: Proof<{ b == c }>)
    -> Proof<{ a == c }>
{
    Eq::trans(ab, bc)
}

pub fn map<A>(
    r: fn(A) -> Prop,
    s: fn(A) -> Prop,
    found: Exists<{ |a: A| r(a) }>,
    step: fn(a: A, ha: Proof<{ r(a) }>) -> Proof<{ s(a) }>,
) -> Exists<{ |a: A| s(a) }> {
    let (a, ha) = found;
    let hs = step(a, ha);
    (a, hs)
}
```

A braced generic argument is a single logic expression. A proposition
variable can also be written as `Proof<p>`. The explicit binder on
`Exists` scopes over its predicate only. In particular, `found` above
is evidence of existence and has no projection of type `A`.

## Translation

Fix the signature, visible pure context Γ, declaration identities and
allowed direct dependencies before checking evidence. Use three judgments
for values, evidence and programs as in [composition](composition.md).
A declaration has a telescope of value parameters followed by named
proof parameters. An evidence parameter cannot occur inside a term.
The type parameters remain prenex. The first version rejects interleaved
value and proof parameters instead of silently reordering them.

| Surface type | Propositional interpretation |
| --- | --- |
| `Proof<{ P }>` | P |
| `Exists<{ \|a: A\| Q(a) }>` | ∃ a : A, Q(a) |
| `fn(a: A, h: Proof<{ P(a) }>) -> Proof<{ Q(a) }>` | ∀ a : A, P(a) → Q(a) |
| Mathematical `fn(A) -> Prop` | An object-language function of type A → Prop |

Translate a function to its original `Law` by preserving all mathematical
arguments and mapping the evidence arguments to ordered implications.
The output `Proof` sets the Unit postcondition. An output package sets
the original witness type and open postcondition. Thus the declaration
denotes ∀ x, P₁(x) → … → Pₙ(x) → R(x), with R possibly existential.
The public declaration and permission list are independent inputs.
A function returning a proof of an implication can itself be passed
as evidence and applied. No logical step can consume a spatial resource.
Noel permissions remain in the downstream effect semantics.

## Expressions and composition

Elaboration synthesizes a result from a variable, declared application
or constructor and checks expressions against expected results supplied
by a parameter, a typed binding, a return position or an enclosing
constructor. If the interface cannot be inferred uniquely, annotate
the binding or supply the missing data. The elaborator may construct
evidence, but only the independent validator can accept it.

* A single name denotes the entire result. Binding evidence is cut.
  `let h = greater(n);` binds the existential proof. `h` cannot be
  used as an integer. An unnamed discarded result grants no named fact.
* `let (a, ha) = e;` requires an existential proof. It binds a fresh
  mathematical variable and a distinct fact in the continuation. For
  every a satisfying the predicate the continuation must establish the
  original goal. Returning `(a, hs)` introduces an existential. Returning
  an existing package directly proves the existential without choosing a
  witness. Neither operation extracts executable data.
* Application instantiates mathematical arguments and consumes explicit
  premise evidence, including when the callee is a local hypothesis.
  Structural recursive calls must still resolve to a smaller field.
* A block, `if` or `match` in an evidence position has a local result
  interface. All arms must establish it. A block under binders abstracts
  over its path, then specializes and applies the local theorem. The
  enclosing expression owns the direct permission boundary. No local
  step may escape its lexical scope.
* The tail expression is the result. An explicit `auto()` or `_` asks
  for a hole at a proof position. No implicit proof argument is added.
  Disabling search leaves deterministic elaboration and all explicit
  checks active. An incorrect supplied expression fails even if another
  proof exists. `#[using(...)]` restricts direct evidence dependencies.
  It never supplies a missing argument or changes the target.

The validation path is the existing one. Establishments, logical returns,
subproofs, registered eliminators and contract calls produce mandatory
roots under `Intent`, followed by evidence reconciliation and independent
Alaya replay. Substitution requires the same judgment, visibility and
resource interface. A replacement must validate all of its own roots.
The surrounding program may receive a different certificate.

### A function as a reason

[Five complete clients](../corpus/compose/README.md) all pass the same
abstract package to the same `map`. In the local lemma form `carry`
denotes its whole quantified statement. Writing `carry(hx)` instantiates
it and consumes a premise. For a bare polymorphic function only type
parameters may be recovered from its expected proposition. No mathematical
argument or proof is supplied. A recursive name cannot be passed as a
proof of the theorem being established.

The expected type of a closure determines a sequence of Forall and Imp
introductions. Explicit binder annotations must agree. A tuple in a
conjunction position supplies both proofs. In a package position the
first component supplies a mathematical witness. A bare closure needs
an expected type. A bare pair of proofs can synthesize a conjunction.

In [by_cases](../crates/examples/src/nesting.rs) the final equality and
`next` fix the goal of the left operand, so we can put a case split
directly in a transitivity inference.

```rust
Eq::trans(
    match proof::or(split) {
        Left(hp) => left(hp),
        Right(hq) => right(hq),
    },
    next,
)
```

When neither neighbour reveals a middle term, give an intermediate
fact a type or use a calculation. Probing for a proposition can never
discharge the corresponding premise. Every operand is elaborated again
in position. See the [earlier explicit block](../crates/examples/src/composition.rs).

[NestingBook](../NestingBook.lean) installs the four concrete statements
and audits the generated accounting and completeness theorems. The
[regression](../scripts/nesting.py) compares the two old and new
declarations modulo their module prefix. The corpus compares the actual
map specialization, available catalog, inner cases and the effect of
opening one hole. These are executable checks of the Rust frontend.
The source completeness theorem below covers the canonical spelling,
and the replacement theorems concern checked judgments. They give no
general correctness theorem for Rust closure inference or extraction.

## Compatibility and proof obligations

The reference pair at the end of the first migration is
[Alaya 1eb9ce9](https://github.com/Wybxc/Alaya/commit/1eb9ce9211f9bad6df6eda297993ae0f94ab4801)
and [SVR 0715053](https://github.com/Wybxc/self-verified-rust/commit/07150539410ee38da1cb48c6f2d1857f3bf3ff6d).
See [the module map](migration.md) for the first migration.

The older `#[theorem]` files remain supported as a distinct syntax at
the declaration boundary. A declaration cannot mix the two conventions.
Both feed the same proof program and certificate semantics. Existing
runtime fixtures stay fixed. The low-level `by_contract!` form remains
the reflection entry for a complete derivation of the unopened judgment.
This preserves sharing, scope extensions and all 21 inference forms.
Ordinary proof functions use parameters and tail expressions directly.

The [canonical function reader](../Svr/Proof/Surface/Function.lean)
decodes a signature, an ordered permission list and a proof body from
the source alone. `FunctionSource.relative_complete` recovers the same
statement, logical result, exact derivation, mandatory root and review
action. `Acceptance.function_complete` starts with an actual successful
run of Alaya validation. See [the exact hypotheses and executable
roundtrips](completeness.md#explicit-signatures-from-the-same-derivations).
The wider Rust grammar, name resolution and bidirectional inference
are still an experimental front-end boundary.

## Direct references and hole permissions

Ordinary explicit sites select the linked policy. The checker takes the
IDs of the current environment, in link order, and intersects them with
the enclosing block boundary. This includes previously checked declarations.
The current declaration, future declarations and any rule removed by the
verifier are absent. Direct statement aliases fail before planning. A
reference requests an instance of an existing rule and contributes to the
dependency report only when present in the checked derivation. It never
adds an ID to the policy. The source and answer file are separate inputs.

The verifier records the narrower default search palette for holes. On
splicing, it validates each proposal against that palette intersected with
the parent's permission list before checking the complete expression.
An explicit `#[using(...)]` selects linked IDs and local facts for a
site, including its holes. Ordinary `let` and applications need no such
annotations. The enclosing boundary still applies. For example, the
following proof can use the new fact `fresh` but cannot use `hq`.

```rust
#[using(hp)]
pub fn take(p: Prop, q: Prop, hp: proof!(p), hq: proof!(q)) -> proof!(p) {
    let fresh = hp;
    #[using(fresh)]
    return fresh;
}
```

On an ordinary proof function, `using` applies to the premises and
captured context on entry. A later `using(hq)` fails even in a local
function. A structured `return` can introduce the same lexical boundary.
On an individual evidence expression the list limits its direct inputs,
including captured facts in a nested block. It has no effect on the
continuation of a `let`. A cover annotation governs its premises. The
cover itself and calculation joins must respect the enclosing boundary.
The structural rules for introduction, cut, elimination of a package,
a conditional and the registered datatype principle remain part of
checked assembly. A decreasing match opens the signature in each arm,
so the restriction goes inside each arm. New facts and permitted calls
on smaller fields remain usable there. The list never introduces an IH.

The legacy implicit obligations retain their old defaults. A reflected
`by_contract!` judgment retains the exact ordered permission list from
the fixed specification. A second list on the macro is rejected.

`Boundary.mem_linked` characterizes the filtered catalog and
`Authored.hole_subset` proves containment for arbitrary palettes.
`Focus.restrict_names` and `restrict_locals` characterize retained evidence.
`restrict_rules` proves every surviving rule was permitted by the parent
and occurs on the new list. These are properties of individual masks.
[The lexical tests](../scripts/policies.py) and the independent kernel
controls in [AccountTest](../Svr/Proof/AccountTest.lean) exercise nesting
and stale jobs. Rust placement of the masks remains outside these proofs.
`Intent` independently reconstructs the policy and the kernel checks
the schedule in each installed `accounted` theorem. The Rust annotations
and their wire encoding remain part of the staging boundary.

### Which declaration does a call name?

For `step(ha)`, select the declaration before recovering arguments.
A hypothesis in lexical scope, an inner proof function and an earlier
function in this module take precedence over imported short names in
that order. The explicit language rejects reusing a local function
name for a value or a fact in its scope. Declarations read from a public
interface never gain lexical priority from a matching path prefix.

If both `left::step` and `right::step` are imported, write the path.
The same applies to a registered rule and an import with the same short
name. Import order, argument types, expected conclusions and permission
lists cannot resolve this ambiguity. In particular, `#[using(left::step, ha)]`
with the call `step(ha)` still fails. In the other direction, spelling
`right::step(ha)` explicitly cannot restore a hidden rule. Two logical
IDs with the very same qualified Rust spelling are a conflict in the
ordinary syntax. The canonical evidence language retains exact IDs.

[Resolution tests](../crates/proof/tests/resolution.rs) check both
import orders, higher-order references and competing names. The
[replay controls](../scripts/policies.py) use a local and a module
function that can both establish the claim, then change which one
the source calls. Resolution is tested Rust code. The independent
checker consumes stable identifiers and checks the effective permission
and the derivation again.

### Constructor labels in patterns and terms

The same label can occur in the pattern `Const(n)` and the
expression `right == Const(0)`. Both select the registered `Expr.const`
constant. The family descriptor supplies the label. The signature
still supplies the constant's type and the argument type of `0`.
See the [complete proof](../crates/examples/src/smart_add.rs).

A pattern is read in the matched family. In a mathematical expression
a lexical variable wins first. Otherwise a constructor label must
identify one constant, including any ordinary name with that spelling.
If different families use `Base`, qualify it as `Nat::Base` even if
the expected type suggests `Nat`. `List::Cons` is valid in a list
pattern. An unrelated family qualifier is rejected. The [tests](../scripts/zero.py)
compare qualified constructor calls with the original calculation
of append associativity, including all proof steps and permissions.
These are Rust name resolution rules. The verifier operates on the
resulting logical constants and the eliminator's registered branch labels.

## Recovering arguments and composing calculations

The application fragment has one chosen head and a prenex telescope
`∀ x₁ … xₘ, P₁ → … → Pₖ → Q`. Use either all m value positions followed
by k evidence arguments, or just the k evidence arguments. Write
`infer()` in selected value positions to keep the others explicit.
For instance, these must produce the same specialization and applications.

```rust
Int::le_trans(a, b, c, hab, hbc)
Int::le_trans(a, infer(), c, hab, hbc)
Int::le_trans(hab, hbc)
```

Only the chosen head, its supplied arguments, their types and an available
expected conclusion constrain the missing values. Match rigid constant,
application and binder structure. A slot can bind a term only if it
can be moved back out of all pattern binders without capturing a local.
Every repeated occurrence must agree and every requested slot must have
a value of the required type. Treat object functions as terms, with no
higher-order unification, extensional guessing or inversion of reduction.
Reject unresolved types, conflicts and ambiguous layouts. No scan for
a suitable proof is permitted. The fallback is the full application.
`infer()` cannot request evidence. At an evidence position `_` and
`auto()` request a proof and remain open under `--no-search`.
The witness of an existential is never a recoverable argument of its
eliminator. Opening it still requires a scoped continuation.

The implementation uses `calls/recover.rs`. The Rust comparison in
`scripts/calculations.py` checks identical specialization and proof steps
after reparsing the three forms against the same verifier. It also checks
polymorphic higher-order and local applications. `Recovery.lower_iff`
proves that undoing a shift succeeds exactly for a term from the outer
scope. `Recovery.unique` and `Recovery.no_escape` prove the single-slot
properties for observed occurrences. This is a Lean model of binder
handling. The Rust matcher itself is outside this theorem. Every emitted
instantiation still goes through the ordinary Alaya verifier.

Inside `Eq::lift`, [ordered placement](congruence.md#giving-a-reason-its-expected-equality)
can also supply the expected type to a selected application, local proof
block or explicit hole. With `step: fn(i: A) -> proof!(g(i) == h(i))`,
`|i| Eq::lift(step())` proves the quantified equality between `f(g(i))`
and `f(h(i))`. Ambiguity is diagnosed before any hole is offered to a solver.

### First-class calculations

A calculation is a structured expression with an inferred relation,
first and last endpoint. Repeating endpoints keeps the exact mathematical
claim of every edge visible, even in a single-line calculation.

```rust
let ac = calc! {
    a <= b => hab;
    b <= c => { hbc };
};
Int::le_trans(ac, hcd)
```

Each row requires an explicit right hand side. Use `=> auto()` for an
open edge. Adjacent endpoints must agree. The verifier composes each
prefix with the next row, in order. A calculation
can supply a proof argument or a branch result through the same local
contract and cut as a block. Checking its last endpoint alone would lose
the author's intermediate obligations. Legacy terminal calculations use
their older syntax with implicit requests and remain available in legacy
declarations.

The first implementation is in [calculations.rs](../crates/examples/src/calculations.rs).
Every expression calculation becomes a scoped local proof consumed by its
parent, with a distinct requirement for each row. The independent schedule
also checks the sequence of targets. `Calculation.check_iff` equates that
test with a nonempty path at the fixed relation instance.
`Calculation.compose` is conditional on transitivity and evidence for all
edges. `Calculation.replace` preserves connectedness when replacing an
interior path with the same endpoints. It cannot grant proof permissions.
`Calculation.homogeneous_iff` proves agreement with this earlier checker
for a transitive relation when every join yielding it combines that
relation with itself.
[Mixed rows](../Svr/Proof/Rows.lean) generalize this test. For example,
the two applications of a local existential lemma in
[the strict bound](../corpus/two_steps/README.md) establish `n < a`
and `a < b`. Both witnesses are arbitrary.

```rust
let bound = calc! {
    n + 1 <= a => Int::next_le_of_lt(ha);
    _ < b => hb;
};
(b, bound)
```

The table contains an ordered pair of relation heads, their result
and the ID of an existing theorem. For each registered join exactly
one entry must exist before permission checking. Its heads and theorem
share the same type arguments. After specializing at
`x, y, z`, the theorem must read `R(x,y) → S(y,z) → T(x,z)`. No
coercions, inserted intermediate points or alternative regroupings
are involved. The first row needs only its own proof.

Rust sees the three relation names to synthesize the type of `bound`.
It can type a homogeneous expression when its combining theorem is
disabled, so the independent planner can report the missing rule. The
planner checks the actual registered theorem at every join, including
visibility in the enclosing proof. It emits ordinary applications in
the assembly certificate. Intent separately recomputes the relation
and endpoint from every row in the fixed program.

`Calculation.authorized_iff` characterizes unique selection and permission.
`checkRows_iff` describes exactly the accepted sequence. `Continue.replace`
preserves the incoming and outgoing relations as well as their endpoints.
`composeRows` is conditional on the interpreted join laws and individual
edges. It concerns the mathematical fold, without a blanket assumption
that registration is correct. Alaya checks all the actual applications
and `CalculationBook.two_steps` installs the concrete Rust proof.
The Rust parser and profile projection are tested, outside these theorems.

[Endpoint transport](transport.md) extends the fold to heads carrying
their own type arguments. Equality on exactly one side preserves the
other relation. The planner emits congruence and transport, rejecting
a second possible interpretation in the table. Two successive equalities
still require a registered join. See the [filter comparison](../corpus/transport/README.md)
for both directions and a localized proof hole.

`scripts/calculations.py` tests first-class uses, a captured binder,
policy narrowing, a missing answer, wrong and disconnected edges and
independent reconstruction for equality, Nat order and Int order.

## Layouts tried on complete proofs

The [Proof Style Corpus](../corpus/README.md) compares full declarations.
A type-position `proof!(P)` denotes `Proof<{ P }>`, and
`exists!(x: A, Q(x))` denotes `Exists<{ |x: A| Q(x) }>`. Both are parsed
inside the staging module. They do not evaluate P or introduce a Rust
projection. An underscore as the left operand of a later infix calculation
row copies the preceding infix right operand in the same lexical scope.
It never looks up a proof. The right side of `=>` remains mandatory.
The map and short-order comparisons test equality of the entire emitted
program, including the original row sites. The older expression macro
`proof!(target, block)` remains a distinct compatibility form in term
position. The new code uses ordinary blocks in that position.

## Recursive calls

A binding such as `let ih = reverse_reverse(tail);` uses the ordinary
argument matcher. Its head resolves through the existing structural
invocation instruction. Each supplied premise gets its own mandatory
root. The planner checks that the selected argument is an actual recursive
field, and the independent schedule repeats the check. The current
declaration is never an axiom in the catalog. An explicit binding keeps
the induction step visible even when a later row requests automation.
A recursive application also fits in a proof position. Compare these
two rows from [the induction study](../corpus/recursion/README.md).

```rust
_ == append(one, tail) => Eq::lift(single, ih);
_ == append(one, tail) => Eq::lift(single, reverse_reverse(tail));
```

The first follows a binding of `ih`. In the second, both replacements
and their reasons occur in the same order. The elaborator puts the
invocation and an immediate use of its result inside a local proof.
The generated private result can establish only its own postcondition.
A recursive package may be returned intact or explicitly opened with
a pair pattern. Passing the recursive function itself as a value would
lose the check on the argument and is rejected.

An ordinary local lemma, proof closure or block inherits the surrounding
induction hypothesis. A new decreasing declaration starts with no
smaller fields of its own. [Capture.checked](../Svr/Proof/Capture.lean)
proves that success of the planner's active recursive resolver requires
the specified argument, after lexical substitution, to equal a smaller
subject in scope. `Capture.common_field` compares successful resolution
and the independent intent check, assuming matching lexical slots,
active names and decreasing index. The two lists of available fields
need not coincide. These theorems concern the lowered application.
[CaptureBook](../CaptureBook.lean) checks concrete lowered programs and
the circular variant. [Rust and replay controls](../scripts/recursion.py)
exercise name resolution, permission restrictions on premises and
scopes under binders. The Rust parser and lowering remain outside
the theorem.

A mathematical let has a scope-indexed definition. The argument matcher
can unfold it when comparing two terms, including under a binder.
An abstract witness obtained from an existential has no definition.
Only the independent planner instantiates the actual proof obligations.
In the [filter comparison](../corpus/filter_length_le/README.md) the
recovered arguments give the same two checked arithmetic derivations
as supplying the lengths explicitly.

The [substitution comparison](../corpus/eval_subst/README.md) also tests
a limited forwarding convention. In a recursive application, one bare
`..` occupies a nonempty run of mathematical arguments at the same
positions in the active decreasing declaration. The elaborator copies the bound
names before matching. It cannot stand for a structural argument or a
proof. Its meaning differs from both `infer()` (solve a mathematical
constraint) and `auto()` (request evidence). This is an experiment in
the staged language. It has no effect on runtime Rust.

[Forward](../Svr/Proof/Forward.lean) models a single such gap after
resolving the active law, separating the premise list and resolving
any written mathematical constraints. For example, these three calls
use the same proof and name the same subject.

```rust
eval_with(x, s, env, mapped, variables)
eval_with(x, .., mapped, variables)
eval_with(x, .., variables)
```

* `expand_iff` and `width_unique` determine the one nonempty interval,
  preserve all hints and require one proof argument per premise.
* `explicit` proves equality of the call and hint with the result of
  spelling every forwarded name. It assumes distinct names in the
  lexical value scope. It does not assume planning succeeds.
* `preserved` uses the actual substitution operation on a successful
  read with an arbitrary inner and outer environment. It identifies
  the value at every forwarded position with its original value.
* `key_written` locates the decreasing position outside the gap.
  `checked` identifies a common smaller field there when the planner
  and the independent intent check succeed on matching slots, active
  declaration and index. A written `infer()` in this position still
  needs a uniquely determined argument. The field check still runs.

The model starts with resolved arguments. Choosing the active
declaration, parsing Rust and splitting those lists are frontend work.
[Variable tests](../scripts/variables.py) check every interval inside
`s, env, mapped` under two pattern fields and two lets. They also test
a mathematical placeholder in the subject position, shadowing and
missing evidence. [Filter tests](../scripts/induction.py) keep the
decreasing argument on the **right** in `filter_length_le(.., tail)`.
Neither use case grants access to a new rule.

### A shared definition before induction

In [the environment comparison](../corpus/environment/README.md), the
substitution proof defines `let mapped = |i: Nat| eval(s(i), env);`
once before `match e`. Each constructor branch uses that same definition.
The variable case displays the reason for introducing it.

```rust
Var(i) => {
    calc! {
        eval(subst(s, e), env) == eval(s(i), env) => Eq::lift(Expr::subst_var(s, i));
        _ == mapped(i) => Eq::beta();
        _ == eval(e, mapped) => Eq::symm(Expr::eval_var(i, mapped));
    }
}
```

Only pure mathematical abbreviations are accepted in this prefix. Each
right hand side is resolved before field names exist, with earlier
abbreviations in scope. The structural match still scrutinizes the
declared decreasing argument directly. The elaborator inserts the field
slots between prior abbreviations and parameters, leaving nearer lambda
binders unchanged. This produces ordinary branch-local lets. They do not
create assumptions. A proof-producing call, assertion or witness pattern
cannot be copied by this transformation.

[Abbreviations](../Svr/Proof/Abbreviations.lean) proves that the actual
`fill` succeeds with the same term after insertion, or fails in both
layouts. Its list theorem accounts for dependent abbreviations. Given a
successful expansion in the specialized parameter environment, `frame`
connects the shifted prefix to the actual `Intent.walk` of the continuation
by the local [replacement rule](composition.md). The ordinary planner
still checks types and the structural induction principle.

`Eq::beta()` needs an expected equality. It requests reflexivity of the
left endpoint followed by Alaya's conversion to the displayed target, with
a default budget of 4096 steps per proposition. Supply a literal as in
`Eq::beta(32)` to change it. Both normalizations must finish and return
identical syntax. Registered functions remain constants. In particular
the last row above still needs the evaluation law. A binding outside a
calculation needs an equality annotation when no type can be synthesized.

[Beta.checked_inputs](../Svr/Proof/Beta.lean) starts at the individual
instructions. The conversion must cite the successful reflexivity step.
The type on the target equality must match the type inferred for the
left operand. Under unique type and constant identifiers this recovers
typed representatives of the operands with equal values in every
interpretation and environment. In particular this supplies the premise
for [application congruence](congruence.md).

[Beta.validated](../Svr/Proof/BetaHistory.lean) starts at a successful
Alaya validation of the two-instruction certificate. It recovers both
instruction checks from the actual history, including the same-scope
reference. The resulting judgment fixes the original target, registry
and context. The shared type erases to the displayed type and the two
operands erase to the displayed terms. Their denotations agree even if
the interpretation assigns an arbitrary meaning to the symbol `Eq`. The
proof follows normalization of the operands under a constant head.

[EnvironmentBook](../EnvironmentBook.lean) installs the entire proof
and checks the variable row's exact target and two-step derivation via
`Refine.work`. `assigned_source` projects that row from the installed
source account at index 5. `reviewed` starts from a successful search-free
review of the fixed program and yields `Beta.Judgment` for that exact row,
including its `Int` type. [The general review theorem](expressions.md#which-author-evidence-reached-validation)
relates the source and planner orders. The executable run and axiom
audits complement this conditional theorem about the Lean action.
[FocusedBook](../FocusedBook.lean) installs the variant that asks for
five proofs. Its `same_row` compares laws, variable claims up to path,
authored expressions and the exact beta derivation. The row now has
index 2. `reviewed` obtains the same semantic conclusion for every
successful run with submitted answers. `checked_constant` recovers the
separate validation and direct permissions of the constant case hole.
See [mixed review](expressions.md#when-only-some-reasons-are-supplied-by-the-author).

The [executable comparison](../scripts/environment.py)
connects the staged Rust syntax to the installed input. Parsing Rust
and elaborating local names into that program remain front-end checks.

## Binding the parts of a typing derivation

In the [explicit STLC book](../crates/examples/src/typing.rs) the
conclusion of application inversion is an existential whose predicate is
a conjunction.

```rust
let (domain, (hf, hx)) = Typing::app_inv(ht);
match Step::application(reduces) {
    Beta(a, body, (redex, shape)) => {
        let function = Typing::cast_term(hf, redex);
        let (domain_eq, hbody) = Typing::arrow_inv(function);
        let argument: proof!(typed(ctx, x, a)) = Typing::cast_type(hx, domain_eq);
        let image = Typing::singleton(argument);
        let beta: proof!(typed(ctx, sub(single(x), body), ty)) =
            substitution(hbody, image);
        Typing::cast_term(beta, Eq::symm(shape))
    }
    Function(g, (inner, shape)) => {
        let ih: proof!(typed(ctx, g, arr(domain, ty))) = preservation(hf, inner);
        let app = Typing::apply_term(ih, hx);
        Typing::cast_term(app, Eq::symm(shape))
    }
    Argument(y, (inner, shape)) => {
        let ih: proof!(typed(ctx, y, domain)) = preservation(hx, inner);
        let app = Typing::apply_term(hf, ih);
        Typing::cast_term(app, Eq::symm(shape))
    }
}
```

The outer pair eliminates an existential. The inner pair eliminates a
pure conjunction by two projections. Each named projection becomes a
separate cut with a checked derivation from the parent alone. A later
`using(hf)` can exclude `hx` even when two projections would prove the
same proposition. This mechanism accepts only the logical `And` and
does not project separating conjunction.

In a nested conjunction pattern `_` leaves a component unnamed. It
does not stand for a search request, an implicit mathematical input or
an existential witness. There is no generated projection job for that
component. The right-hand side still owes the entire conjunction.
The enclosing pure context can retain the parent fact. Restrict a
site's direct dependencies explicitly with `using` if that matters.
The [cross-crate client](cross-crate.md#explicit-client-under-revision)
also shows why the verifier requires the callee itself on the list at
a restricted public call, even when that call creates no premise jobs.

An application of a registered cover takes the premises as explicit
evidence. Its final proposition parameter comes from the enclosing
goal. Here the proposition proved by `reduces` determines the three
mathematical arguments. The direct spelling is
`Step::application(f, x, out, reduces)`. The planner independently
checks the principle, its premise and the coverage and field arity of
its branches. Only the initial match on the declared decreasing
argument substitutes a constructor for that argument during matching.
Ordinary data cases introduce equations. The two mechanisms have
different proof rules.

[TypingBook](../TypingBook.lean) uses the STLC registry and the new
fixed program alone. The 20 substitution roots and 38 preservation
roots are closed. The prior book's claims are compared after erasing
only the source names of hypotheses. The beta case depends on the
newly installed substitution theorem. Tests in
[typing_proofs.py](../scripts/typing_proofs.py) change the binder lift,
remove the helper and a case, cross case scopes and substitute an
unauthorized sibling of identical type. The executable checks cover
the Rust lowering examples. Lean checks the resulting judgments and
program accounting, without a general proof of the Rust parser.

To see both rebuilt judgments at an abstraction, compare
[the proof using ordinary transport](../crates/examples/src/transport.rs).
In either notation `Typing::lift(hs)` and the induction on the body
remain explicit. The [substitution comparison](../corpus/substitution/README.md)
separates annotations from changes to the derivation and to solver use.
[Congruence and transport](congruence.md#using-a-proved-judgment) explains
the direction of each equality.
