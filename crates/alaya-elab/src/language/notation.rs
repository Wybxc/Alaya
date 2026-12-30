//! Source shorthand for a parameterized logic. The ordinary Alaya signature,
//! including its BI argument, is what gets checked and exported.
use super::{Law, Profile};
use quote::ToTokens;
use std::{borrow::Cow, collections::BTreeSet};
use syn::{
    Expr, Item, ItemFn, parse_quote,
    visit::{self, Visit},
    visit_mut::{self, VisitMut},
};

/// An implicit carrier may occur under an arrow, e.g. a predicate V → IProp.
/// Explicitly binding IProp opts out of all the shorthand.
fn implicit(f: &ItemFn) -> bool {
    struct UsesCarrier(bool);
    impl Visit<'_> for UsesCarrier {
        fn visit_type_macro(&mut self, t: &syn::TypeMacro) {
            // A closed entailment such as emp ⊢ pure(φ) can quantify over
            // the BI without mentioning IProp in any value parameter.
            if t.mac.path.is_ident("proof")
                && let Ok(Expr::Call(call)) =
                    t.mac.parse_body_with(crate::math::formula::proposition)
                && matches!(&*call.func, Expr::Path(p) if p.qself.is_none() && p.path.is_ident("entails"))
            {
                self.0 = true;
            }
        }
        fn visit_type_path(&mut self, p: &syn::TypePath) {
            self.0 |= p.qself.is_none() && p.path.is_ident("IProp");
            visit::visit_type_path(self, p);
        }
    }
    if f.sig.generics.type_params().any(|t| t.ident == "IProp") {
        return false;
    }
    let mut used = UsesCarrier(false);
    used.visit_signature(&f.sig);
    used.0
}

pub(super) fn expand<'a>(items: &'a [Item], profile: &Profile, imports: &[Law]) -> Cow<'a, [Item]> {
    if !profile
        .catalog
        .constants
        .iter()
        .any(|c| c.id == "BI.entails")
        || !items
            .iter()
            .any(|i| matches!(i, Item::Fn(f) if implicit(f)))
    {
        return Cow::Borrowed(items);
    }
    let mut calls = BTreeSet::new();
    for item in items {
        if let Item::Fn(f) = item
            && implicit(f)
        {
            calls.insert(f.sig.ident.to_string());
        }
    }
    for law in imports {
        if matches!(law.args.first(), Some((name, crate::Ty::Con(id, _))) if name == "__alaya_bi" && id == "BI")
        {
            calls.insert(law.id.clone());
            calls.insert(law.id.rsplit("::").next().unwrap().to_owned());
        }
    }
    for d in &profile.definitions {
        if matches!(d.args.first(), Some(crate::Ty::Con(id, _)) if id == "BI") {
            calls.insert(d.id.replace('.', "::"));
        }
    }
    let mut visitor = Expand(calls);
    let mut out = items.to_vec();
    for item in &mut out {
        if let Item::Fn(f) = item
            && implicit(f)
        {
            f.sig.generics.params.push(parse_quote!(IProp));
            f.sig.inputs.insert(0, parse_quote!(__alaya_bi: BI<IProp>));
            visitor.visit_item_fn_mut(f);
        }
    }
    Cow::Owned(out)
}

struct Expand(BTreeSet<String>);

impl VisitMut for Expand {
    fn visit_type_macro_mut(&mut self, ty: &mut syn::TypeMacro) {
        if ty.mac.path.is_ident("proof")
            && let Ok(mut expr) = ty.mac.parse_body_with(crate::math::formula::proposition)
        {
            self.visit_expr_mut(&mut expr);
            ty.mac.tokens = expr.into_token_stream();
        }
    }

    fn visit_expr_call_mut(&mut self, c: &mut syn::ExprCall) {
        visit_mut::visit_expr_call_mut(self, c);
        let Expr::Path(name) = &mut *c.func else {
            return;
        };
        if name.qself.is_some() || name.path.leading_colon.is_some() {
            return;
        }
        let id = name
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::");
        if matches!(
            id.as_str(),
            "entails"
                | "sep"
                | "wand"
                | "emp"
                | "pure"
                | "empty"
                | "either"
                | "all_of"
                | "some_of"
                | "satisfies"
        ) {
            let symbol = &name.path.segments[0];
            name.path = parse_quote!(BI::#symbol);
        } else if !self.0.contains(&id) {
            return;
        }
        c.args.insert(0, parse_quote!(__alaya_bi));
    }
}
