use alaya::spec::{Model, math::Int};
use alaya::model;
use std::io::Write;

#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Mode {
    Sentinel,
    Higher,
    Flag,
}

pub struct Choice {
    value: i8,
}

impl Model for Choice {
    type Value = Int;

    #[model]
    fn model(self) -> Self::Value {
        self.value.model()
    }
}

#[alaya::ensures(result.1 == !flip)]
#[alaya::ensures(result.0.model() == pair.0.model() || result.0.model() == pair.1.model())]
#[alaya::ensures(mode == Mode::Higher ==> result.0.value >= pair.0 && result.0.value >= pair.1)]
#[alaya::ensures(mode == Mode::Flag && flip ==> result.0.value == pair.0)]
#[alaya::ensures(mode == Mode::Flag && !flip ==> result.0.value == pair.1)]
#[alaya::ensures(mode == Mode::Sentinel && (pair.0 == -128 || pair.0 == -1) ==> result.0.value == pair.1)]
#[alaya::ensures(mode == Mode::Sentinel && pair.0 != -128 && pair.0 != -1 ==> result.0.value == pair.0)]
pub fn choose(pair: (i8, i8), flip: bool, mode: Mode) -> (Choice, bool) {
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
    (Choice { value: x }, !flip)
}

fn main() {
    let mut out = Vec::new();
    for m in [Mode::Sentinel, Mode::Higher, Mode::Flag] {
        for flip in [false, true] {
            for x in i8::MIN..=i8::MAX {
                for y in i8::MIN..=i8::MAX {
                    let (z, f) = choose((x, y), flip, m);
                    out.extend_from_slice(&[z.value as u8, f as u8]);
                }
            }
        }
    }
    std::io::stdout().write_all(&out).unwrap();
}
