#[logic]
fn even(n: Nat) -> Prop { exists(|k: Nat| n == 2 * k) }

#[theorem]
fn double_even(n: Nat) -> Prop { even(2 * n) }

#[theorem]
fn add_zero(x: Nat) -> Prop { x + 0 == x }
