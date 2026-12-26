use svr_limit_client::three;
use svr_limits::maximum;

#[test]
fn extremes_ties_and_orderings() {
    let words = [i32::MIN, -1, 0, 1, i32::MAX];
    for a in words {
        for b in words {
            assert_eq!(maximum(a, b), a.max(b));
            for c in words {
                assert_eq!(three(a, b, c), a.max(b).max(c));
            }
        }
    }
}
