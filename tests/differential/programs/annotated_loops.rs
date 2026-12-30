#![feature(stmt_expr_attributes, proc_macro_hygiene)]

pub fn drain(mut n: u8) {
    #[alaya::invariant(own(n))]
    #[alaya::decreases(n)]
    while n > 0 {
        n -= 1;
    }
}

#[alaya::ensures(result == n)]
pub fn move_units(n: u8) -> u8 {
    let mut a = 0u8;
    let mut b = n;
    #[alaya::invariant(own(a))]
    #[alaya::invariant(points_to(b, n - a))]
    #[alaya::decreases(n - a)]
    'all: loop {
        if b == 0 {
            break 'all;
        }
        a += 1;
        b -= 1;
    }
    a
}

#[alaya::requires(either(points_to(pair.1, 0), points_to(pair.1, 1)))]
#[alaya::ensures(sep(points_to(pair.1, 1), pure(pair.0 == old(pair.0))))]
pub fn finish(pair: &mut (u8, u8)) {
    #[alaya::invariant(either(points_to(pair.1, 0), points_to(pair.1, 1)))]
    while pair.1 == 0 {
        pair.1 += 1;
    }
    alaya::proof!(sep(own(pair.0), points_to(pair.1, 1)), auto());
}

#[alaya::ensures(result == 0)]
pub fn nested(mut i: u8, n: u8) -> u8 {
    #[alaya::invariant(own(i))]
    while i > 0 {
        let mut j = n;
        #[alaya::invariant(sep(own(i), own(j)))]
        #[alaya::decreases(j)]
        while j != 0 {
            j -= 1;
        }
        i -= 1;
    }
    i
}

#[alaya::requires(sep(points_to(*v, false), pure(!flag || _n != 0)))]
#[alaya::ensures(sep(points_to(*v, flag), pure(!*v || _n != 0)))]
pub fn record(v: &mut bool, flag: bool, _n: u8) {
    *v = flag;
    alaya::proof!(points_to(*v, flag), auto());
}

#[alaya::requires(some_of(|v| sep(points_to(x.0, v), points_to(x.1, v))))]
#[alaya::ensures(some_of(|v| sep(points_to(x.1, v), pure(v == 0), points_to(x.0, v))))]
pub fn both(x: &mut (u8, u8)) {
    #[alaya::invariant(some_of(|m| sep(
        points_to(x.0, m),
        some_of(|n| sep(points_to(x.1, n), pure(m == n)))
    )))]
    #[alaya::decreases(x.0)]
    while x.0 > 0 {
        alaya::proof! {
            assert!(some_of(|w| sep(points_to(x.1, w), points_to(x.0, w))), auto());
        }
        x.0 -= 1;
        x.1 -= 1;
    }
}
