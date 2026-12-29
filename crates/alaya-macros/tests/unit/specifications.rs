use super::*;

fn expand(item: Item) -> Result<Tokens> {
    super::expand(item, None)
}

#[test]
fn check_clauses_against_member_types_before_erasing_the_syntax() {
    let valid = parse_quote! {
        trait Order {
            #[ensures(Self::holds(x, result))]
            fn bound(x: i32, y: i32) -> i32;
            #[ghost] fn holds(x: Int, result: Int) -> Prop;
        }
    };
    expand(valid).unwrap();
    let wrong_sort = parse_quote! {
        trait Order {
            #[ensures(Self::holds(x, result))]
            fn bound(x: i32, y: i32) -> i32;
            #[ghost] fn holds(x: Nat, result: Int) -> Prop;
        }
    };
    let wrong_body = parse_quote! {
        impl Order for Max {
            #[ghost] fn holds(x: Int, result: Int) -> Prop { x }
            fn bound(x: i32, y: i32) -> i32 { ::ops::max(x, y) }
        }
    };
    assert!(expand(wrong_sort).is_err());
    assert!(expand(wrong_body).is_err());
}

#[test]
fn methods_cannot_drop_resources_or_change_the_promise_in_an_impl() {
    let missing_field = parse_quote! {
        trait Pick {
            #[ensures(result.entry == p.entry.0)]
            fn pick(p: &mut (i32, i32)) -> &mut i32;
        }
    };
    let weaker = parse_quote! {
        impl Pick for Left {
            #[ensures(result.entry == result.entry)]
            fn pick(p: &mut (i32, i32)) -> &mut i32 { ::ops::left(p) }
        }
    };
    for input in [missing_field, weaker] {
        assert!(expand(input).is_err());
    }
}
