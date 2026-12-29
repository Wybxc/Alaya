#[alaya::requires(u8::MIN <= x + y && x + y <= u8::MAX)]
#[alaya::ensures(result == x + y)]
pub fn add_u8(x: u8, y: u8) -> u8 {
    x + y
}

#[alaya::requires(u8::MIN <= x - y && x - y <= u8::MAX)]
#[alaya::ensures(result == x - y)]
pub fn sub_u8(x: u8, y: u8) -> u8 {
    x - y
}

#[alaya::requires(u8::MIN <= x * y && x * y <= u8::MAX)]
#[alaya::ensures(result == x * y)]
pub fn mul_u8(x: u8, y: u8) -> u8 {
    x * y
}

#[alaya::requires(i8::MIN <= x + y && x + y <= i8::MAX)]
#[alaya::ensures(result == x + y)]
pub fn add_i8(x: i8, y: i8) -> i8 {
    x + y
}

#[alaya::requires(i8::MIN <= x - y && x - y <= i8::MAX)]
#[alaya::ensures(result == x - y)]
pub fn sub_i8(x: i8, y: i8) -> i8 {
    x - y
}

#[alaya::requires(i8::MIN <= x * y && x * y <= i8::MAX)]
#[alaya::ensures(result == x * y)]
pub fn mul_i8(x: i8, y: i8) -> i8 {
    x * y
}

fn main() {
    use std::io::Write;

    // Outside the contract we still run the release binary. Rust's
    // overflowing operations independently report the machine flag.
    let mut out = Vec::new();
    for x in u8::MIN..=u8::MAX {
        for y in u8::MIN..=u8::MAX {
            let mut emit = |actual: u8, value: u8, overflow: bool| {
                assert_eq!(actual, value);
                out.extend_from_slice(&[value, u8::from(overflow)]);
            };
            let (v, flag) = x.overflowing_add(y);
            emit(add_u8(x, y), v, flag);
            let (v, flag) = x.overflowing_sub(y);
            emit(sub_u8(x, y), v, flag);
            let (v, flag) = x.overflowing_mul(y);
            emit(mul_u8(x, y), v, flag);
            let (x, y) = (x as i8, y as i8);
            let (v, flag) = x.overflowing_add(y);
            emit(add_i8(x, y) as u8, v as u8, flag);
            let (v, flag) = x.overflowing_sub(y);
            emit(sub_i8(x, y) as u8, v as u8, flag);
            let (v, flag) = x.overflowing_mul(y);
            emit(mul_i8(x, y) as u8, v as u8, flag);
        }
    }
    std::io::stdout().write_all(&out).unwrap();
}
