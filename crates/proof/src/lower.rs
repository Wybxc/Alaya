use crate::{
    Book, Hint, Law, Profile, Program, Source,
    calls::Context,
    logic::{Scope, error, plain, site},
};
use alaya::Result;
use syn::{
    Attribute, Expr, FnArg, GenericParam, Item, ItemFn, Path, ReturnType, Token, Visibility,
    punctuated::Punctuated,
};

pub fn message(err: syn::Error) -> String {
    let p = err.span().start();
    format!("{}:{}: {err}", p.line, p.column + 1)
}

// The canonical writer can refer to a single registered identity even
// when its spelling is not a Rust path. A string never adds an import.
enum Permission {
    Named(Path),
    Global(syn::LitStr),
}

impl syn::parse::Parse for Permission {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        if input.peek(syn::LitStr) {
            input.parse().map(Self::Global)
        } else {
            input.parse().map(Self::Named)
        }
    }
}

impl Context<'_> {
    pub fn hint(&self, attrs: &[Attribute]) -> Result<Hint> {
        let mut h = Hint::default();
        let mut solver = false;
        for a in attrs {
            if a.path().is_ident("by") && !solver {
                let name: syn::Ident = a.parse_args().map_err(message)?;
                h.0 = name.to_string();
                solver = true;
            } else if a.path().is_ident("proof") && h.2.is_empty() {
                let evidence = a
                    .parse_args_with(Punctuated::<Expr, Token![,]>::parse_terminated)
                    .map_err(message)?;
                if evidence.is_empty() {
                    return Err(error(a, "proof needs an expression"));
                }
                for e in &evidence {
                    h.add(self, e)?;
                }
            } else if a.path().is_ident("using") && h.1.is_none() {
                let names = a
                    .parse_args_with(Punctuated::<Permission, Token![,]>::parse_terminated)
                    .map_err(message)?;
                h.1 = Some(crate::Access::Only(
                    names
                        .iter()
                        .map(|n| match n {
                            Permission::Named(p) => self.permission(p),
                            Permission::Global(s) => {
                                let id = s.value();
                                if self.linked().any(|law| law.id == id)
                                    || self.scope.profile.catalog.rules.iter().any(|r| r.id == id)
                                {
                                    Ok(id)
                                } else {
                                    Err(error(s, "using: unknown registered identity"))
                                }
                            }
                        })
                        .collect::<Result<_>>()?,
                ));
            } else {
                return Err(error(a, "unknown or repeated solver annotation"));
            }
        }
        Ok(h)
    }

    pub fn declaration(&self, f: &ItemFn, id: String, local: bool) -> Result<Program> {
        let mut body = self.clone();
        let sig = &f.sig;
        if sig.asyncness.is_some()
            || sig.abi.is_some()
            || sig.unsafety.is_some()
            || sig.variadic.is_some()
            || sig.constness.is_some()
            || sig.generics.where_clause.is_some()
        {
            return Err(error(sig, "unsupported theorem signature"));
        }
        if self.linked().any(|d| d.id == id) {
            return Err(error(sig, "duplicate theorem"));
        }
        if local && self.explicit {
            let name = sig.ident.to_string();
            if self.facts.contains(&name)
                || self.scope.vars.iter().any(|(v, _)| *v == name)
                || self.local_function(&name)
            {
                return Err(error(sig, format!("scope: duplicate local name {name}")));
            }
        }
        if local && (!sig.generics.params.is_empty() || !matches!(f.vis, Visibility::Inherited)) {
            return Err(error(
                sig,
                "a local lemma inherits the enclosing type parameters",
            ));
        }
        for g in &sig.generics.params {
            let GenericParam::Type(t) = g else {
                return Err(error(g, "expected a type variable"));
            };
            if !t.attrs.is_empty()
                || !t.bounds.is_empty()
                || t.default.is_some()
                || body.scope.params.contains(&t.ident.to_string())
            {
                return Err(error(t, "expected a fresh type variable without bounds"));
            }
            body.scope.params.push(t.ident.to_string());
        }
        body.explicit = Scope::proof_result(&sig.output);
        if local && self.explicit && !body.explicit {
            return Err(error(
                sig,
                "local proof functions need an explicit evidence result",
            ));
        }
        let mut args = vec![];
        let mut requires = vec![];
        for input in &sig.inputs {
            let FnArg::Typed(p) = input else {
                return Err(error(input, "unexpected self parameter"));
            };
            if !p.attrs.is_empty() {
                return Err(error(p, "parameter attributes are unsupported"));
            }
            let n = plain(&p.pat)?;
            if body.explicit {
                if let Some(input) = body.scope.evidence_type(&p.ty)? {
                    let prop = input.proposition();
                    body.note(&n, prop.clone())?;
                    requires.push((n, prop));
                    continue;
                }
                if !requires.is_empty() {
                    return Err(error(p, "put mathematical inputs before evidence"));
                }
            }
            let ty = body.scope.ty(&p.ty)?;
            args.push((n.clone(), ty.clone()));
            body.push_value(n, ty)?;
        }
        let (result, mut ensures) = match &sig.output {
            ReturnType::Type(_, ty) if body.explicit => {
                let (result, post) = body
                    .scope
                    .evidence_type(ty)?
                    .ok_or_else(|| error(ty, "expected an evidence result"))?
                    .output();
                (result, Some(post))
            }
            ReturnType::Type(_, ty) => (Some(body.scope.ty(ty)?), None),
            ReturnType::Default => (None, None),
        };
        let mut decreases = None;
        let mut theorem = false;
        let mut default = vec![];
        for a in &f.attrs {
            let attr = a.path();
            if body.explicit
                && (attr.is_ident("requires")
                    || attr.is_ident("ensures")
                    || attr.is_ident("theorem"))
            {
                return Err(error(
                    a,
                    "cannot mix explicit proof signatures with theorem attributes",
                ));
            }
            if attr.is_ident("theorem") && !theorem && matches!(a.meta, syn::Meta::Path(_)) {
                theorem = true;
            } else if attr.is_ident("requires") {
                let parts = a
                    .parse_args_with(Punctuated::<Expr, Token![,]>::parse_terminated)
                    .map_err(message)?
                    .into_iter()
                    .collect::<Vec<_>>();
                for part in &parts {
                    crate::logic::unannotated(part)?;
                }
                let (name, p) = match parts.as_slice() {
                    [Expr::Path(n), p] => (
                        n.path.get_ident().ok_or("expected fact name")?.to_string(),
                        p,
                    ),
                    [p] => (String::new(), p),
                    _ => return Err(error(a, "expected a precondition, optionally named")),
                };
                let prop = body.scope.prop(p)?;
                body.note(&name, prop.clone())?;
                requires.push((name, prop));
            } else if attr.is_ident("ensures") && ensures.is_none() {
                let mut post = body.scope.clone();
                if let Some(t) = &result {
                    post.push("result".into(), t.clone())?
                }
                ensures = Some(post.prop(&a.parse_args().map_err(message)?)?);
            } else if attr.is_ident("decreases") && decreases.is_none() {
                let subject: syn::Ident = a.parse_args().map_err(message)?;
                decreases = Some(
                    args.iter()
                        .position(|(n, _)| subject == n.as_str())
                        .ok_or_else(|| error(a, "decreases: unknown parameter"))?,
                );
            } else if attr.is_ident("by") || attr.is_ident("using") {
                default.push(a.clone());
            } else if !attr.is_ident("doc") {
                return Err(error(a, "unknown or repeated theorem annotation"));
            }
        }
        if !theorem && !body.explicit {
            return Err(error(sig, "expected #[theorem]"));
        }
        let law = Law {
            id,
            params: body.scope.params.len(),
            args,
            requires,
            result,
            ensures: ensures.ok_or_else(|| error(sig, "missing #[ensures(...)]"))?,
            decreases,
        };
        body.begin(&law);
        body.laws.push(law.clone());
        let mut hint = body.hint(&default)?;
        if body.explicit
            && let Some(crate::Access::Only(ids)) = &hint.1
        {
            // A complete reflected judgment has its own unopened telescope
            // and an exact ordered list. It cannot take a second mask.
            if let [syn::Stmt::Macro(m)] = f.block.stmts.as_slice()
                && m.mac.path.is_ident("by_contract")
            {
                if m.attrs.iter().any(|a| a.path().is_ident("using")) {
                    return Err(error(m, "by_contract already has a declaration policy"));
                }
            } else {
                let ids = ids.clone();
                hint.1 = None;
                let code =
                    body.block(&f.block, &hint)?
                        .restrict(site(sig), ids, law.decreases.is_some());
                return Ok(Program(site(sig), law, code));
            }
        }
        let code = body.block(&f.block, &hint)?;
        Ok(Program(site(sig), law, code))
    }
}

/// Only the annotated module is staged. Unsupported syntax is rejected before
/// obligations are sent to a solver.
pub fn elaborate(text: &str, profile: &Profile, imports: &[Law]) -> Result<Book> {
    let src = syn::parse_file(text).map_err(message)?;
    let [Item::Mod(m)] = src.items.as_slice() else {
        return Err("expected one inline proof module".into());
    };
    if !src.attrs.is_empty()
        || m.unsafety.is_some()
        || m.attrs.len() != 1
        || !matches!(&m.attrs[0].meta, syn::Meta::Path(p) if crate::logic::path(p).ok().as_deref()==Some("svr_proof.module"))
    {
        return Err(error(m, "expected #[svr_proof::module]"));
    }
    let (_, items) = m
        .content
        .as_ref()
        .ok_or_else(|| error(m, "expected an inline proof module"))?;
    let module = m.ident.to_string();
    let mut scope = Context {
        scope: Scope {
            profile,
            params: vec![],
            vars: vec![],
        },
        imports,
        laws: vec![],
        facts: Default::default(),
        result: None,
        current: String::new(),
        explicit: false,
    };
    let mut book = Book {
        format: "svr/proof/1",
        module,
        programs: vec![],
        exports: vec![],
    };
    for item in items {
        let Item::Fn(f) = item else {
            return Err(error(item, "expected theorem"));
        };
        let id = format!("{}::{}", book.module, f.sig.ident);
        let p = scope.declaration(f, id.clone(), false)?;
        match f.vis {
            Visibility::Public(_) => book.exports.push(id),
            Visibility::Inherited => (),
            _ => return Err(error(f, "expected pub or a private theorem")),
        }
        scope.laws.push(p.1.clone());
        book.programs.push(p);
    }
    if book.programs.is_empty() {
        return Err("empty proof module".into());
    }
    Ok(book)
}

impl Source {
    pub fn lower(&self, profile: &Profile, imports: &[Law]) -> Result<Book> {
        let book =
            elaborate(self.text, profile, imports).map_err(|e| format!("{}:{e}", self.file))?;
        if book.module != self.module {
            return Err("wrong staged module".into());
        }
        Ok(book)
    }
}
