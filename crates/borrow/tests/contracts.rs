use svr_borrow::{first, increase_max, larger_mut};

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
