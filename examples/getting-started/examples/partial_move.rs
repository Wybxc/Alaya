//! Moving a non-Copy component leaves its sibling available.
pub struct Piece {
    pub value: u8,
}

pub struct Pair {
    pub left: Piece,
    pub right: Piece,
}

#[alaya::ensures(result.value == piece.value)]
fn pass(piece: Piece) -> Piece {
    piece
}

#[alaya::total]
#[alaya::ensures(result.left.value == pair.right.value)]
#[alaya::ensures(result.right.value == pair.left.value)]
pub fn swap(mut pair: Pair) -> Pair {
    let left = pass(pair.left);
    let _saved = pair.right.value;
    alaya::proof!(_saved == pair.right.value, { auto() });
    pair.left = pair.right;
    pair.right = left;
    pair
}

fn main() {
    let pair = swap(Pair {
        left: Piece { value: 2 },
        right: Piece { value: 5 },
    });
    assert!(pair.left.value == 5 && pair.right.value == 2);
}
