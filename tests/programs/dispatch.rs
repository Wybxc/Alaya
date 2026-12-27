use alaya::spec;
use std::io::Write;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Mode {
    Sentinel,
    Higher,
    Flag,
}

#[spec]
#[ensures(result.1 == !flip)]
#[ensures(result.0 == pair.0 || result.0 == pair.1)]
#[ensures(mode == Mode::Higher ==> result.0 >= pair.0 && result.0 >= pair.1)]
#[ensures(mode == Mode::Flag && flip ==> result.0 == pair.0)]
#[ensures(mode == Mode::Flag && !flip ==> result.0 == pair.1)]
#[ensures(mode == Mode::Sentinel && (pair.0 == -128 || pair.0 == -1) ==> result.0 == pair.1)]
#[ensures(mode == Mode::Sentinel && pair.0 != -128 && pair.0 != -1 ==> result.0 == pair.0)]
pub fn choose(pair: (i8, i8), flip: bool, mode: Mode) -> (i8, bool) {
    let x = match mode {
        Mode::Sentinel => match pair.0 {
            -128 | -1 => pair.1,
            _ => pair.0,
        },
        Mode::Higher => {
            if pair.0 >= pair.1 {
                pair.0
            } else {
                pair.1
            }
        }
        Mode::Flag => {
            if flip {
                pair.0
            } else {
                pair.1
            }
        }
    };
    (x, !flip)
}

fn main() {
    let mut out = Vec::new();
    for m in [Mode::Sentinel, Mode::Higher, Mode::Flag] {
        for flip in [false, true] {
            for x in i8::MIN..=i8::MAX {
                for y in i8::MIN..=i8::MAX {
                    let (z, f) = choose((x, y), flip, m);
                    out.extend_from_slice(&[z as u8, f as u8]);
                }
            }
        }
    }
    std::io::stdout().write_all(&out).unwrap();
}
