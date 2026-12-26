# Which call proves each bound?

Read the [whole runtime client](../../crates/limit-client/src/consumer.rs) first.

```rust
use svr_limits::maximum;

pub fn three(a: i32, b: i32, c: i32) -> i32 {
    let mid = maximum(a, b);
    maximum(mid, c)
}
```

The only information about `maximum(x, y)` needed here is that its
result bounds both arguments. It could return a third number. The
[public API](../../proofs/limits/public/api.json) also provides two
ingredients for reasoning about that guarantee.

* `cap(x, y, z)` means `x <= z && y <= z`.
* `limits::through` takes proofs of `x <= m`, `y <= m` and `m <= z`.
  It gives a proof of `cap(x, y, z)`. Those three facts determine all
  four mathematical arguments.

The client promises both `cap(a, b, top)` and `cap(b, c, top)`. The
shared input **b** is the interesting one. To put it in the second
pair the proof must follow it through both calls. In the last use
of `through`, `top` itself serves as `m`. This explains the reflexive
last argument.

## Keep the evidence explicit

### Name each whole guarantee first

The two calls are adjacent, just as in the runtime code. Now read
`b_mid` backwards. It comes from `lower`, and the reader has to look
back another line to find which call produced `lower`.

<!-- sample separate closed -->
[separate.rs](separate.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod consumer_laws {
    pub fn three(a: Int, b: Int, c: Int) -> exists!(top: Int, cap(a, b, top) && cap(b, c, top)) {
        let (mid, lower) = limits::maximum(a, b);
        let (top, upper) = limits::maximum(mid, c);
        let (a_mid, b_mid) = lower;
        let (mid_top, c_top) = upper;

        let ab = limits::through(a_mid, b_mid, mid_top);
        let b_top = Int::le_trans(b_mid, mid_top);
        let bc = limits::through(b_top, c_top, Int::le_refl(top));
        (top, (ab, bc))
    }

    pub fn upper_pair(x: Int, y: Int, xy: proof!(x <= y)) -> proof!(cap(x, y, y)) {
        let yy = Int::le_refl(y);
        limits::through(xy, yy, yy)
    }
}
```
<!-- /sample -->

### Split the guarantee beside the value

Here `mid` denotes one mathematical integer. The facts `a_mid` and
`b_mid` record how the two inputs compare with that **same** integer.
Now we can read from the two binding lines directly to the two uses of
`b_mid`. This is my preference for this interface. It also exercises a
real difference in scope. The proofs of `a_mid` and `b_mid` happen
before `top` exists.

<!-- sample direct closed -->
[direct.rs](../../crates/limit-client/src/direct.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod consumer_laws {
    pub fn three(a: Int, b: Int, c: Int) -> exists!(top: Int, cap(a, b, top) && cap(b, c, top)) {
        let (mid, (a_mid, b_mid)) = limits::maximum(a, b);
        let (top, (mid_top, c_top)) = limits::maximum(mid, c);

        let ab = limits::through(a_mid, b_mid, mid_top);
        let b_top = Int::le_trans(b_mid, mid_top);
        let bc = limits::through(b_top, c_top, Int::le_refl(top));
        (top, (ab, bc))
    }

    pub fn upper_pair(x: Int, y: Int, xy: proof!(x <= y)) -> proof!(cap(x, y, y)) {
        let yy = Int::le_refl(y);
        limits::through(xy, yy, yy)
    }
}
```
<!-- /sample -->

### Display the two pairs and the shared edge

This spells out the meaning of `ab` and `bc`. The calculation makes
the role of `mid` clear even if we cover the left-hand sides of the
two bindings. For this short argument `Int::le_trans(b_mid, mid_top)`
already shows the same path. I would use the calculation if one of
the edges needed a local explanation.

<!-- sample claims closed -->
[claims.rs](claims.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod consumer_laws {
    pub fn three(a: Int, b: Int, c: Int) -> exists!(top: Int, cap(a, b, top) && cap(b, c, top)) {
        let (mid, (a_mid, b_mid)) = limits::maximum(a, b);
        let (top, (mid_top, c_top)) = limits::maximum(mid, c);

        let ab: proof!(cap(a, b, top)) = limits::through(a_mid, b_mid, mid_top);
        let b_top = calc! {
            b <= mid => b_mid;
            _ <= top => mid_top;
        };
        let bc: proof!(cap(b, c, top)) = limits::through(b_top, c_top, Int::le_refl(top));
        (top, (ab, bc))
    }

    pub fn upper_pair(x: Int, y: Int, xy: proof!(x <= y)) -> proof!(cap(x, y, y)) {
        let yy = Int::le_refl(y);
        limits::through(xy, yy, yy)
    }
}
```
<!-- /sample -->

## Change only the guidance

The first edge below asks for a proof. It has the same terms, goal
and local context. Its direct rule budget can shrink. The verifier
finds precisely one open job with search disabled. Both plans
agree on the other nine jobs of `three`, the outer assembly and
the entire proof of `upper_pair`. I would keep the explicit
`b_mid`. It tells a reader exactly where the first bound came from.

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod consumer_laws {
    pub fn three(a: Int, b: Int, c: Int) -> exists!(top: Int, cap(a, b, top) && cap(b, c, top)) {
        let (mid, (a_mid, b_mid)) = limits::maximum(a, b);
        let (top, (mid_top, c_top)) = limits::maximum(mid, c);

        let ab: proof!(cap(a, b, top)) = limits::through(a_mid, b_mid, mid_top);
        let b_top = calc! {
            b <= mid => auto();
            _ <= top => mid_top;
        };
        let bc: proof!(cap(b, c, top)) = limits::through(b_top, c_top, Int::le_refl(top));
        (top, (ab, bc))
    }

    pub fn upper_pair(x: Int, y: Int, xy: proof!(x <= y)) -> proof!(cap(x, y, y)) {
        let yy = Int::le_refl(y);
        limits::through(xy, yy, yy)
    }
}
```
<!-- /sample -->

## Keep the older search experiment

This is the unchanged [cache experiment](../../docs/cross-crate.md).
It calls a domain strategy, including on `upper_pair`. This comparison
changes both presentation and automation. It is a useful baseline for
the impact of API edits. It cannot isolate which layout is easier to
read. Here the names of the two numerical results also stand for
evidence in the implicit context. To see why `through` applies, a reader
has to reconstruct that context from the callees.

<!-- sample proofs legacy -->
[proofs.rs](../../crates/limit-client/src/proofs.rs) · **Legacy comparison, replayed with implicit search**

```rust
#[svr_proof::module]
pub mod consumer_laws {
    #[theorem]
    #[ensures(cap(a, b, result) && cap(b, c, result))]
    pub fn three(a: Int, b: Int, c: Int) -> Int {
        let mid = limits::maximum(a, b);
        let top = limits::maximum(mid, c);
        limits::through(a, b, mid, top);
        Int::le_trans(b, mid, top);
        #[by(enclose)]
        have!(last_pair, cap(b, c, top));
        return top;
    }

    #[theorem]
    #[requires(x <= y)]
    #[ensures(cap(x, y, y))]
    #[by(enclose)]
    pub fn upper_pair(x: Int, y: Int) {}
}
```
<!-- /sample -->

## Change the API

Under the stronger [published contract](../../experiments/limits/contract/public/api.json)
a call also guarantees that its result equals one of its inputs. The
[revised client](../../experiments/limits/direct.rs) changes two lines.
The rest of the direct version above stays byte for byte the same.

```rust
        let (mid, (_, (a_mid, b_mid))) = limits::maximum(a, b);
        let (top, (_, (mid_top, c_top))) = limits::maximum(mid, c);
```

An underscore here skips a name inside a pure conjunction. We still
check the whole right-hand side. The conjunction is ordinary pure
knowledge and may remain available in the enclosing context. Use
`#[using(...)]` to narrow permissions. The projection paths changed.
Each now first takes the right part of the stronger guarantee.
The two-layer layout in the first version makes this change visible
away from the calls. If an API returns many unrelated facts it may be
worth naming the full guarantee and describing it separately.

## A logical proof with no matching runtime return

The local function below can package up the desired witness.
Its caller knows only that a witness exists. The type gives no
equation identifying the new value with the second result. To see
this, read the function's signature with its body covered. This is
why the client can prove the existential statement but cannot use this
return operand as a trace of `three`.

<!-- sample repack logical -->
[repack.rs](repack.rs) · **Replayed as a logical theorem, rejected as a runtime trace**

```rust
#[svr_proof::module]
pub mod consumer_laws {
    pub fn three(a: Int, b: Int, c: Int) -> exists!(top: Int, cap(a, b, top) && cap(b, c, top)) {
        let (mid, (a_mid, b_mid)) = limits::maximum(a, b);
        let (top, (mid_top, c_top)) = limits::maximum(mid, c);

        let ab = limits::through(a_mid, b_mid, mid_top);
        let b_top = Int::le_trans(b_mid, mid_top);
        let bc = limits::through(b_top, c_top, Int::le_refl(top));
        fn repack() -> exists!(z: Int, cap(a, b, z) && cap(b, c, z)) {
            (top, (ab, bc))
        }
        let (z, both) = repack();
        (z, both)
    }

    pub fn upper_pair(x: Int, y: Int, xy: proof!(x <= y)) -> proof!(cap(x, y, y)) {
        let yy = Int::le_refl(y);
        limits::through(xy, yy, yy)
    }
}
```
<!-- /sample -->

[Style checks](../../scripts/client_styles.py) stage every file,
compare the two statements with the older experiment and replay
against the public exports. The [logical check](../../scripts/Repack.lean)
also validates the equivalent direct invocation of the local proof.
The runtime linker rejects both. [The integration test](../../scripts/m4.py)
builds the selected direct client and its legacy comparison against
both public revisions. These are reading judgments and executable checks.
We have no user study of these layouts.
