//! Use an algebraic proof to justify a shortcut in a Rust implementation.
#[alaya::module]
pub mod algebra {
    pub fn drop_zero(
        x: Int,
        y: Int,
        scale: Int,
        zero: proof!(y == 0),
    ) -> proof!((x + y) * scale == x * scale) {
        calc! {
            (x + y) * scale == (x + 0) * scale by zero;
            _ == x * scale by Int::add_zero();
        }
    }
}

use alaya::spec;

#[spec]
#[requires(-100 <= x + y && x + y <= 100)]
#[requires(-100 <= (x + y) * scale && (x + y) * scale <= 100)]
#[ensures(result == (x + y) * scale)]
#[using(algebra::drop_zero(x, y, scale))]
pub fn scaled(x: i32, y: i32, scale: i32) -> i32 {
    if y == 0 { x * scale } else { (x + y) * scale }
}

fn main() {
    assert_eq!(scaled(3, 0, 4), 12);
    assert_eq!(scaled(3, -1, 4), 8);
}
