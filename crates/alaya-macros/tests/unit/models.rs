use super::*;

#[test]
fn structural_models_cannot_drop_duplicate_or_swap_fields() {
    for body in ["a.model()", "a.model(), a.model()", "b.model(), a.model()"] {
        let text = format!("match self {{ Self::Add(a,b) => Self::Value::Add({body}) }}");
        assert!(cases(&syn::parse_str(&text).unwrap()).is_err(), "{body}");
    }
}
