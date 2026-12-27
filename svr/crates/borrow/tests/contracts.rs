use svr_borrow::{bump_twice, first, increase_max, larger_mut};

const VALUES: [i32; 8] = [
    i32::MIN,
    i32::MIN + 1,
    -10,
    -1,
    0,
    1,
    i32::MAX - 1,
    i32::MAX,
];

#[test]
fn returned_borrow_tracks_the_client_write() {
    for a in VALUES {
        for b in VALUES {
            let mut p = (a, b);
            let f = first(&mut p);
            assert_eq!(*f, a);
            *f = -8;
            assert_eq!(p, (-8, b));
            for n in VALUES {
                let mut p = (a, b);
                let r = larger_mut(&mut p);
                assert_eq!(*r, a.max(b));
                let nested = &mut *r;
                *nested = 17;
                assert_eq!(*r, 17);
                *r = n;
                assert!((a >= b && p == (n, b)) || (b >= a && p == (a, n)));
            }
        }
    }
}

#[test]
fn client_uses_only_the_maximum() {
    for a in VALUES {
        for b in VALUES {
            let mut p = (a, b);
            if let Some(want) = a.max(b).checked_add(1) {
                increase_max(&mut p);
                assert_eq!(p.0.max(p.1), want);
            }
        }
    }
}

#[test]
fn equal_inputs_distinguish_the_two_implementations() {
    let mut p = (4, 4);
    increase_max(&mut p);
    assert_eq!(
        p,
        if cfg!(feature = "raw") {
            (5, 4)
        } else {
            (4, 5)
        }
    );
}

#[test]
fn nested_exit_is_distinct_from_the_final_parent_write() {
    for a in VALUES {
        for b in VALUES {
            for limit in VALUES {
                let mut p = (a, b);
                let mid = bump_twice(&mut p, limit);
                let advance = |x: i32| {
                    if x < limit {
                        x.checked_add(1).unwrap()
                    } else {
                        x
                    }
                };
                let child = advance(a.max(b));
                let parent = advance(child);
                assert_eq!(mid, child);
                assert_eq!(p.0.max(p.1), parent);
                assert!((a >= b && p == (parent, b)) || (b >= a && p == (a, parent)));
            }
        }
    }
}

#[test]
fn saturation_joins_with_or_without_a_second_write() {
    for (limit, mid, last) in [(4, 4, 4), (5, 5, 5), (6, 5, 6)] {
        let mut p = (4, 4);
        assert_eq!(bump_twice(&mut p, limit), mid);
        assert_eq!(
            p,
            if cfg!(feature = "raw") {
                (last, 4)
            } else {
                (4, last)
            }
        );
    }
}
