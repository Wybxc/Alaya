use alaya::spec;
use alaya::spec::math::{Int, Prop};

#[spec]
pub trait Ordered {
    type Value;

    #[ghost]
    fn le(a: Self::Value, b: Self::Value) -> Prop;

    #[law]
    fn transitive(
        a: Self::Value,
        b: Self::Value,
        c: Self::Value,
        ab: proof!(Self::le(a, b)),
        bc: proof!(Self::le(b, c)),
    ) -> proof!(Self::le(a, c));
}

pub struct Descending;

#[spec]
impl Ordered for Descending {
    type Value = Int;

    #[ghost]
    fn le(a: Self::Value, b: Self::Value) -> Prop {
        b <= a
    }

    #[law]
    fn transitive(
        x: Self::Value,
        y: Self::Value,
        z: Self::Value,
        xy: proof!(Self::le(x, y)),
        yz: proof!(Self::le(y, z)),
    ) -> proof!(Self::le(x, z)) {
        let xz: proof!(Self::le(x, z)) = Int::le_trans(yz, xy);
        xz
    }
}

#[spec]
#[requires(<Descending as Ordered>::le(keys.0, keys.1))]
#[requires(<Descending as Ordered>::le(keys.1, keys.2))]
#[using(<Descending as Ordered>::transitive(keys.0, keys.1, keys.2))]
#[ensures(result + keys.2 == keys.0)]
#[ensures(<Descending as Ordered>::le(keys.0, result))]
pub fn span(keys: (u32, u32, u32)) -> u32 {
    keys.0 - keys.2
}

fn main() {
    assert_eq!(span((8, 4, 1)), 7);
}
