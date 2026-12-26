#[svr_proof::module]
pub mod reasoning {
    #[theorem]
    #[requires(given, x <= y)]
    #[ensures(x <= x)]
    pub fn keep_assertion(x: Int, y: Int) {
        #[by(assumption)]
        #[using(given, Int::lt_add_one)]
        assert!(x <= y);
    }

    #[theorem]
    #[requires(ab, a <= b)]
    #[requires(bc, b <= c)]
    #[requires(cd, c <= d)]
    #[ensures(a <= d)]
    pub fn bounds(a: Int, b: Int, c: Int, d: Int) {
        calc! {
            a <= b;
            b <= c;
            c <= d;
        }
    }

    #[theorem]
    #[requires(a == b)]
    #[requires(b == c)]
    #[requires(c == d)]
    #[ensures(a == d)]
    pub fn equalities<T>(a: T, b: T, c: T, d: T) {
        calc! {
            a == b;
            b == c;
            c == d;
        }
    }

    #[theorem]
    #[requires(when, Imp(test, x <= bound))]
    #[ensures(result <= bound)]
    pub fn select(test: Prop, x: Int, bound: Int) -> Int {
        if test {
            return x;
        } else {
            return bound;
        }
    }

    #[theorem]
    #[requires(lt, x < y)]
    #[requires(le, y <= z)]
    #[ensures(x <= z)]
    pub fn named(x: Int, y: Int, z: Int) {
        let weak = Int::le_of_lt(x, y);
        #[using(weak)]
        have!(bound, x <= y);
        #[using(bound, le)]
        let chain = Int::le_trans(x, y, z);
        #[using(chain)]
        show!(x <= z);
    }
}
