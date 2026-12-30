//! A local theorem abstracts the observations at this exact MIR location.
use alaya::proof;

#[alaya::requires(pair.0 < u8::MAX)]
#[alaya::ensures(pair.0 == old(pair.0) + 1 && pair.1 == old(pair.1))]
pub fn advance(pair: &mut (u8, u8)) {
    proof! {
        let room: proof!(pair.0 < 255) = auto();
        assert!(pair.0 + 1 <= 255, {
            let bound = Int::next_le_of_lt(room);
            bound
        });
        assert!(sep(own(pair.1), own(pair.0)), from(
            (p = own(pair.0), q = own(pair.1)),
            |(left, right)| {
                let swap: proof!(entails(sep(p, q), sep(q, p))) = |(a, b)| (b, a);
                let exchanged = apply(swap, left, right);
                exchanged
            }
        ));
    }
    pair.0 += 1;
    proof!((pair.0 + 0) + 0 == pair.0, {
        let identity = Int::add_zero(pair.0);
        Eq::trans(Int::add_zero(pair.0 + 0), identity)
    });
}

fn main() {}
