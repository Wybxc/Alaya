//! This file is compiled as a fresh downstream crate in both Cargo profiles.
#[alaya::ensures(result == 0)]
pub fn count(mut n: u8) -> u8 {
    while n > 0 {
        n -= 1;
    }
    n
}

pub fn plain(mut i: i32) -> i32 {
    while i < 0 {
        i += 1;
    }
    i
}

#[alaya::ensures(result == 100)]
pub fn climb() -> u32 {
    let mut i: u32 = 0;
    while i < 100 {
        i += 1;
    }
    i
}

#[alaya::ensures(result == n)]
pub fn up(n: u8) -> u8 {
    let mut k: u8 = 0;
    while k < n {
        k += 1;
    }
    k
}

#[alaya::ensures(*x == 0)]
pub fn shrink(x: &mut u8) {
    while *x != 0 {
        *x -= 1;
    }
}

#[alaya::ensures(result == 0)]
pub fn nested(mut i: u8, n: u8) -> u8 {
    while i != 0 {
        let mut j = n;
        while j != 0 {
            j -= 1;
        }
        i -= 1;
    }
    i
}

#[alaya::ensures(result == n)]
pub fn transfer(n: u8) -> u8 {
    let mut a = 0u8;
    let mut b = n;
    loop {
        alaya::proof! {
            assert!(a + b == n, auto());
            auto()
        }
        if b == 0 {
            break;
        }
        a += 1;
        b -= 1;
    }
    a
}
