//! The Rust compiler typechecks each clause in the same lexical scope as
//! the executable. No string parser and no runtime call are needed.
use super::{Tokens, binding, operation::Views};
use alaya_elab::math::formula::predicate;
use quote::quote;
use syn::visit_mut::{self, VisitMut};
use syn::{Error, Expr, ExprCall, FnArg, ItemFn, LitStr, Result, ReturnType, parse_quote};

/// Keep the actual Rust item for rustc to resolve. Its operands
/// are machine integers in Rust and mathematical integers in the model.
struct GhostCalls;

impl VisitMut for GhostCalls {
    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        if let Expr::Call(call) = e
            && let Expr::Path(member) = &*call.func
        {
            if member.qself.is_none() && member.path.is_ident("old") {
                *call.func = parse_quote!(::alaya::spec::contract::old);
                return;
            }
            if member.qself.is_none() && member.path.is_ident("unwound") {
                *call.func = parse_quote!(::alaya::spec::contract::unwound);
                return;
            }
            if member.qself.is_none() && member.path.is_ident("refers_to") {
                *call.func = parse_quote!(::alaya::spec::contract::refers_to);
                return;
            }
            let marker = match &member.qself {
                Some(q) if q.as_token.is_some() => quote!(predicate),
                None => quote!(logic),
                _ => return,
            };
            let args = call.args.iter();
            let attrs = &call.attrs;
            *e = parse_quote! {
                #(#attrs)* ::alaya::spec::contract::#marker(#member, (#(#args,)*))
            };
        }
    }
}

fn spatial(formula: alaya_elab::math::spatial::Formula<'_>) -> Tokens {
    use alaya_elab::math::spatial::Formula::*;
    let root = quote!(::alaya::spec::contract::spatial);
    let term = |e: &Expr| {
        let mut value = e.clone();
        GhostCalls.visit_expr_mut(&mut value);
        value
    };
    match formula {
        Emp => quote!(#root::emp()),
        Pure(p) => {
            let p = term(&p);
            quote!(#root::pure(#p))
        }
        Own(p) => quote!(#root::own(#p)),
        PointsTo(p, v) => {
            let v = term(&v);
            quote!(#root::points_to(#p, #v))
        }
        ExistsAt(x, body) => {
            let body = spatial(*body);
            quote!(#root::exists_at(#x, #body))
        }
        Sep(p, q) => {
            let (p, q) = (spatial(*p), spatial(*q));
            quote!(#root::sep(#p,#q))
        }
        Either(p, q) => {
            let (p, q) = (spatial(*p), spatial(*q));
            quote!(#root::either(#p,#q))
        }
    }
}

fn clause(attr: &syn::Attribute) -> Result<Expr> {
    let mut e = attr.parse_args_with(predicate)?;
    if let Some(formula) = alaya_elab::math::spatial::read(&e)? {
        return syn::parse2(spatial(formula));
    }
    GhostCalls.visit_expr_mut(&mut e);
    Ok(e)
}

/// Keep both the target and operands in HIR. Rust resolves a proof book
/// or the associated marker selected by a qualified trait application.
fn application(call: ExprCall) -> Result<Tokens> {
    let Expr::Path(mut f) = *call.func else {
        return Err(Error::new_spanned(
            call.func,
            "expected a proof module and lemma",
        ));
    };
    if f.qself.as_ref().is_some_and(|q| q.as_token.is_none())
        || f.path.segments.len() < 2
        || f.path.segments.iter().any(|s| !s.arguments.is_empty())
    {
        return Err(Error::new_spanned(f, "expected module::lemma(arguments)"));
    }
    let id = f.path.segments.last().unwrap().ident.clone();
    let key = if f.qself.is_some() {
        super::specification::law_marker(&id)
    } else {
        parse_quote!(BOOK)
    };
    f.path.segments.last_mut().unwrap().ident = key;
    let lemma = LitStr::new(&id.to_string(), id.span());
    let args = call.args.iter();
    Ok(quote! { (&#f, #lemma, (#(#args,)*)) })
}

fn named(attr: &syn::Attribute, name: &str) -> bool {
    let path = attr.path();
    let mut parts = path.segments.iter().map(|s| &s.ident);
    path.is_ident(name)
        || (parts.next().is_some_and(|p| p == "alaya")
            && parts.next().is_some_and(|p| p == name)
            && parts.next().is_none())
}

// A local constant carries no execution step. The compiler also checks
// the expansion identity and the owning item before reading this marker.
fn take_total(attrs: &mut Vec<syn::Attribute>) -> Result<Option<Tokens>> {
    let mut marker = None;
    for attr in std::mem::take(attrs) {
        if !named(&attr, "total") {
            attrs.push(attr);
            continue;
        }
        if marker.is_some() {
            return Err(Error::new_spanned(attr, "duplicate total requirement"));
        }
        match &attr.meta {
            syn::Meta::Path(_) => {}
            syn::Meta::List(l) if l.tokens.is_empty() => {}
            _ => return Err(Error::new_spanned(attr, "total takes no arguments")),
        }
        marker = Some(quote! {
            #[allow(dead_code)]
            const __ALAYA_TOTAL: () = ();
        });
    }
    Ok(marker)
}

/// The same macro resolves clauses in a separate scope with the
/// callback's own arguments and return value.
fn operation(
    index: usize,
    arg: &mut syn::PatType,
    model: &mut syn::Type,
    generics: &syn::Generics,
    views: &mut Views,
) -> Result<Option<Tokens>> {
    let declared = arg
        .attrs
        .iter()
        .position(|attr| named(attr, "operation"))
        .map(|i| arg.attrs.remove(i).parse_args::<syn::TypeBareFn>())
        .transpose()?;
    let sig = if let Some(sig) = &declared {
        let valid_receiver = matches!(&*arg.ty, syn::Type::Reference(r) if r.mutability.is_some())
            && matches!(sig.inputs.first().map(|p| &p.ty),
                Some(syn::Type::Reference(r)) if r.mutability.is_some() &&
                    matches!(&*r.elem, syn::Type::Tuple(t) if !t.elems.is_empty()));
        if !valid_receiver {
            return Err(Error::new_spanned(
                sig,
                "an FnMut operation needs a mutable receiver and a nonempty &mut tuple as its first argument",
            ));
        }
        views.infer(generics, &arg.ty, sig)?;
        *model = sig.inputs[0].ty.clone();
        sig
    } else if let syn::Type::BareFn(sig) = &*arg.ty
        && !arg.attrs.is_empty()
    {
        sig
    } else {
        return Ok(None);
    };
    if sig.unsafety.is_some()
        || sig.abi.is_some()
        || sig.variadic.is_some()
        || sig.lifetimes.is_some()
    {
        return Err(Error::new_spanned(
            sig,
            "expected a safe Rust function pointer",
        ));
    }
    let total = take_total(&mut arg.attrs)?;
    let mut params = Vec::new();
    for (i, p) in sig.inputs.iter().enumerate() {
        let id = match &p.name {
            Some((id, _)) => id.clone(),
            None if arg.attrs.is_empty() => quote::format_ident!("__arg_{i}"),
            None => {
                return Err(Error::new_spanned(
                    p,
                    "name each operation argument in the function pointer type",
                ));
            }
        };
        if id == "result" || !p.attrs.is_empty() {
            return Err(Error::new_spanned(
                p,
                "expected an operation argument other than result",
            ));
        }
        let ty = &p.ty;
        params.push(quote!(#id: #ty));
    }
    let helper = quote::format_ident!("__alaya_operation_{index}");
    let resources = Tokens::new();
    #[cfg(feature = "language")]
    let resources = if arg.attrs.iter().any(|a| named(a, "spatial")) {
        let script = spatial_script(&mut arg.attrs, sig, false)?;
        let marker = quote::format_ident!("__alaya_resources_{index}");
        quote! {
            #[allow(dead_code, unused_variables, clippy::too_many_arguments)]
            fn #marker(#(#params),*) {
                ::alaya::proof! { #script }
            }
        }
    } else {
        resources
    };
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    for attr in std::mem::take(&mut arg.attrs) {
        if named(&attr, "requires") {
            requires.push(clause(&attr)?)
        } else if named(&attr, "ensures") {
            ensures.push(clause(&attr)?)
        } else {
            return Err(Error::new_spanned(
                attr,
                "expected requires or ensures on this operation",
            ));
        }
    }
    let result: syn::Type = match &sig.output {
        ReturnType::Type(_, ty) => *ty.clone(),
        ReturnType::Default => parse_quote!(()),
    };
    let (pre, post) = (requires.len(), ensures.len());
    Ok(Some(quote! {
        #[allow(dead_code, unused_variables, clippy::too_many_arguments, clippy::absurd_extreme_comparisons)]
        fn #helper(#(#params,)* result: #result) -> ::alaya::spec::Clauses<#pre,#post> {
            #total
            ::alaya::spec::Clauses { requires:[#(#requires),*], ensures:[#(#ensures),*] }
        }
        #resources
    }))
}

/// The executable retains F. Only ghost clauses see the checked layout
/// of its captures, so no Rust expression can access the erased fields.
fn operations(sig: &mut syn::Signature) -> Result<(Vec<Tokens>, syn::Signature)> {
    let mut operations = vec![];
    let mut model = sig.clone();
    let mut views = Views::default();
    for (i, (param, ghost)) in sig.inputs.iter_mut().zip(&mut model.inputs).enumerate() {
        if let (FnArg::Typed(arg), FnArg::Typed(view)) = (param, ghost)
            && let Some(helper) = operation(i, arg, &mut view.ty, &sig.generics, &mut views)?
        {
            if !matches!(&*arg.ty, syn::Type::BareFn(_)) {
                model.generics = Default::default();
            }
            view.attrs = arg.attrs.clone();
            operations.push(helper);
        }
    }
    views.visit_signature_mut(&mut model);
    Ok((operations, model))
}

#[cfg(feature = "language")]
fn spatial_script(
    attrs: &mut Vec<syn::Attribute>,
    declaration: &impl quote::ToTokens,
    executable: bool,
) -> Result<Tokens> {
    let mut ghosts = None;
    let mut pre = None;
    let mut post = None;
    let mut rules = Vec::new();
    for attr in std::mem::take(attrs) {
        // One qualified predicate per side supplies the ghost telescope.
        // Ordinary clauses still go through the typed Rust helper. This
        // includes fixed field views such as sep(...) and points_to(...).
        if ((named(&attr, "requires") || named(&attr, "ensures"))
            && attr
                .parse_args::<Expr>()
                .and_then(alaya_elab::language::inline::predicate::Application::new)
                .is_err())
            || (named(&attr, "using") && attr.parse_args::<ExprCall>().is_ok())
        {
            attrs.push(attr);
            continue;
        }
        let slot = if named(&attr, "spatial") {
            &mut ghosts
        } else if named(&attr, "requires") {
            &mut pre
        } else if named(&attr, "ensures") {
            &mut post
        } else if named(&attr, "using") {
            if !executable {
                return Err(Error::new_spanned(
                    attr,
                    "abstract operations declare a contract without proof rules",
                ));
            }
            rules.push(attr.meta.require_list()?.tokens.clone());
            continue;
        } else {
            attrs.push(attr);
            continue;
        };
        let args = if named(&attr, "spatial") && matches!(attr.meta, syn::Meta::Path(_)) {
            Tokens::new()
        } else {
            attr.meta.require_list()?.tokens.clone()
        };
        if slot.replace(args).is_some() {
            return Err(Error::new_spanned(attr, "duplicate spatial clause"));
        }
    }
    let (Some(ghosts), Some(pre), Some(post)) = (ghosts, pre, post) else {
        return Err(Error::new_spanned(
            declaration,
            "a spatial contract needs requires and ensures",
        ));
    };
    let script = quote!(contract!(|#ghosts| #pre, #post #(, #rules)*););
    alaya_elab::language::inline::predicate::annotation(&script.to_string())?;
    Ok(script)
}

/// A predicate application has no Rust evaluation. The marker resolves its
/// module in HIR and binds its operands at the entry of the executable.
#[cfg(feature = "language")]
fn predicates(mut f: ItemFn) -> Result<Tokens> {
    let script = spatial_script(&mut f.attrs, &f.sig, true)?;
    super::loops::expand_assertions(&mut f.block)?;
    typed_contract(&mut f)?;
    f.block
        .stmts
        .insert(0, parse_quote!(::alaya::proof! { #script }));
    Ok(quote!(#f))
}

pub(super) fn expand(mut f: ItemFn) -> Result<Tokens> {
    if let Some(marker) = take_total(&mut f.attrs)? {
        f.block.stmts.insert(0, syn::parse2(marker)?);
    }
    #[cfg(feature = "language")]
    if f.attrs.iter().any(|attr| named(attr, "spatial")) {
        return predicates(f);
    }
    super::loops::expand(&mut f.block)?;
    typed_contract(&mut f)?;
    Ok(quote!(#f))
}

fn typed_contract(f: &mut ItemFn) -> Result<()> {
    let (operations, sig) = operations(&mut f.sig)?;
    if !f.attrs.iter().any(|a| {
        ["requires", "ensures", "using", "decreases"]
            .iter()
            .any(|s| named(a, s))
    }) {
        if !operations.is_empty() {
            f.block.stmts.insert(
                0,
                syn::parse2(quote! {{
                    #[allow(unused_imports)]
                    use ::alaya::spec::contract::IntegerModel as _;
                    #(#operations)*
                }})?,
            );
        }
        return Ok(());
    }
    let sig = &sig;
    let result: syn::Type = match &sig.output {
        ReturnType::Type(_, ty) => *ty.clone(),
        ReturnType::Default => parse_quote!(()),
    };
    if sig.constness.is_some()
        || sig.asyncness.is_some()
        || sig.abi.is_some()
        || sig.variadic.is_some()
        || !sig.generics.params.is_empty()
        || sig.generics.where_clause.is_some()
    {
        return Err(Error::new_spanned(
            sig,
            "expected a monomorphic Rust function",
        ));
    }
    // Reassignments affect the executable binding. The contract parameter
    // denotes its immutable entry value, including for `mut n: u8`.
    let mut inputs = sig.inputs.clone();
    for param in &mut inputs {
        let FnArg::Typed(arg) = param else {
            return Err(Error::new_spanned(param, "expected a free function"));
        };
        if let syn::Pat::Ident(pat) = arg.pat.as_mut() {
            pat.mutability = None;
        }
        if !arg.attrs.is_empty() || binding(&arg.pat)? == "result" {
            return Err(Error::new_spanned(
                param,
                "expected a plain parameter other than `result`",
            ));
        }
    }
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut uses = Vec::new();
    let mut decreases = None;
    for attr in std::mem::take(&mut f.attrs) {
        let is = |name| named(&attr, name);
        if is("requires") {
            requires.push(clause(&attr)?);
        } else if is("ensures") {
            ensures.push(clause(&attr)?);
        } else if is("using") {
            uses.push(application(attr.parse_args()?)?);
        } else if is("decreases") {
            let mut rank = attr.parse_args::<Expr>()?;
            GhostCalls.visit_expr_mut(&mut rank);
            if decreases
                .replace(quote!(let __alaya_decreases = #rank;))
                .is_some()
            {
                return Err(Error::new_spanned(
                    attr,
                    "duplicate recursive decreases clause",
                ));
            }
        } else {
            f.attrs.push(attr);
        }
    }
    let (pre, post) = (requires.len(), ensures.len());
    inputs.push(parse_quote!(result: #result));
    let evidence = (!uses.is_empty()).then(|| {
        quote! {
            let _ = (#(#uses,)*);
        }
    });
    // Ghost arithmetic is unbounded. Comparing a product with i32::MAX
    // is meaningful here even when the Rust operands have type i32.
    // Scope the extension method to the ghost clauses. In particular it
    // cannot participate in method resolution in the executable body.
    let clauses = syn::parse2(quote! {{
        #[allow(unused_imports)]
        use ::alaya::spec::contract::IntegerModel as _;
        #(#operations)*
        #[allow(dead_code, unused_variables, clippy::too_many_arguments,
                clippy::absurd_extreme_comparisons)]
        fn __alaya_contract(#inputs) -> ::alaya::spec::Clauses<#pre, #post> {
            #evidence
            #decreases
            ::alaya::spec::Clauses {
                requires: [#(#requires),*],
                ensures: [#(#ensures),*],
            }
        }
    }})?;
    f.block.stmts.insert(0, clauses);
    Ok(())
}
