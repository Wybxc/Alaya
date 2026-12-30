use crate::Result;
use crate::language::{
    Book, Hint, Law, Profile, Program, Source,
    calls::Context,
    logic::{Scope, argument, error, site},
};
use syn::{
    Attribute, Expr, Item, ItemFn, Path, ReturnType, Stmt, Token, Visibility,
    punctuated::Punctuated, visit::Visit,
};

pub(crate) use crate::logic::message;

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

pub(super) fn abbreviation(f: &ItemFn) -> bool {
    f.attrs.iter().any(|a| a.path().is_ident("logic"))
}

/// Infer only the author-written outer structural match. An ordinary
/// case split stays a case split. The planner still checks every call
/// against the registered recursive fields of its constructor.
fn induction_parameter(f: &ItemFn, law: &Law, profile: &Profile) -> Option<usize> {
    let Stmt::Expr(Expr::Match(m), None) = f.block.stmts.last()? else {
        return None;
    };
    let Expr::Path(subject) = &*m.expr else {
        return None;
    };
    let ident = subject.path.get_ident()?;
    let index = law.args.iter().position(|(name, _)| ident == name)?;
    let crate::Ty::Con(sort, _) = &law.args[index].1 else {
        return None;
    };
    if !profile.families.iter().any(|family| &family.id == sort) {
        return None;
    }
    struct Recursion<'a> {
        name: &'a syn::Ident,
        found: bool,
    }
    impl<'ast> Visit<'ast> for Recursion<'_> {
        fn visit_item(&mut self, _: &'ast Item) {}
        fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
            if matches!(&*call.func, Expr::Path(p) if p.qself.is_none()
                && p.path.segments.len() == 1 && &p.path.segments[0].ident == self.name)
            {
                self.found = true;
            } else {
                syn::visit::visit_expr_call(self, call);
            }
        }
    }
    let mut calls = Recursion {
        name: &f.sig.ident,
        found: false,
    };
    calls.visit_expr_match(m);
    calls.found.then_some(index)
}

impl<'a> Context<'a> {
    pub(super) fn for_module(profile: &'a Profile, imports: &'a [Law]) -> Self {
        Self {
            scope: Scope {
                aliases: vec![],
                profile,
                params: vec![],
                vars: vec![],
            },
            imports,
            laws: vec![],
            facts: Default::default(),
            result: None,
            current: String::new(),
            quoted: false,
        }
    }

    pub fn hint(&self, attrs: &[Attribute]) -> Result<Hint> {
        let mut h = Hint::default();
        let mut solver = false;
        for a in attrs {
            if a.path().is_ident("by") && !solver {
                let name: syn::Ident = a.parse_args().map_err(message)?;
                h.0 = name.to_string();
                solver = true;
            } else if a.path().is_ident("using") && h.1.is_none() {
                let names = a
                    .parse_args_with(Punctuated::<Permission, Token![,]>::parse_terminated)
                    .map_err(message)?;
                h.1 = Some(crate::language::Access::Only(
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

    pub(super) fn header(&mut self, sig: &syn::Signature, id: String) -> Result<Law> {
        self.scope.signature(sig)?;
        let ReturnType::Type(_, output) = &sig.output else {
            return Err(error(
                sig,
                "return evidence with proof!(...) or exists!(...)",
            ));
        };
        let mut args = vec![];
        let mut requires = vec![];
        for input in &sig.inputs {
            let (n, ty) = argument(input)?;
            if let Some(input) = self.scope.evidence_type(ty)? {
                let prop = input.proposition();
                self.note(&n, prop.clone())?;
                requires.push((n, prop));
                continue;
            }
            if !requires.is_empty() {
                return Err(error(ty, "put mathematical inputs before evidence"));
            }
            let ty = self.scope.ty(ty)?;
            args.push((n.clone(), ty.clone()));
            self.push_value(n, ty)?;
        }
        let (result, ensures) = self
            .scope
            .evidence_type(output)?
            .ok_or_else(|| error(output, "return evidence with proof!(...) or exists!(...)"))?
            .output();
        Ok(Law {
            id,
            params: self.scope.params.len(),
            args,
            requires,
            result,
            ensures,
            decreases: None,
        })
    }

    pub fn declaration(&self, f: &ItemFn, id: String, local: bool) -> Result<Program> {
        let mut body = self.clone();
        let sig = &f.sig;
        if self.scope.profile.abbreviation(&sig.ident.to_string()) {
            return Err(error(
                &sig.ident,
                "name already denotes a mathematical definition",
            ));
        }
        if self.linked().any(|d| d.id == id) {
            return Err(error(sig, "duplicate theorem"));
        }
        if local {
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
        let mut law = body.header(sig, id)?;
        let mut decreases = None;
        let mut default = vec![];
        for a in &f.attrs {
            let attr = a.path();
            if attr.is_ident("decreases") && decreases.is_none() {
                let subject: syn::Ident = a.parse_args().map_err(message)?;
                decreases = Some(
                    law.args
                        .iter()
                        .position(|(n, _)| subject == n.as_str())
                        .ok_or_else(|| error(a, "decreases: unknown parameter"))?,
                );
            } else if attr.is_ident("by") || attr.is_ident("using") {
                default.push(a.clone());
            } else if !attr.is_ident("doc") {
                return Err(error(a, "unknown or repeated theorem annotation"));
            }
        }
        law.decreases = decreases.or_else(|| induction_parameter(f, &law, self.scope.profile));
        body.begin(&law);
        body.laws.push(law.clone());
        let mut hint = body.hint(&default)?;
        let code = if let [syn::Stmt::Macro(m)] = f.block.stmts.as_slice()
            && m.mac.path.is_ident("by_contract")
        {
            if !m.attrs.is_empty() || local || law.decreases.is_some() {
                return Err(error(
                    m,
                    "quote a whole top-level declaration without local annotations",
                ));
            }
            let e = m.mac.parse_body::<syn::Expr>().map_err(message)?;
            body.quoted = true;
            body.scope.vars.clear();
            body.scope.aliases.clear();
            body.facts = Default::default();
            crate::language::evidence::add_at(&mut hint, &body, &e, None)?;
            crate::language::Code::Contract(site(&m.mac), hint)
        } else if let Some(crate::language::Access::Only(ids)) = hint.1.take() {
            body.block(&f.block, &hint)?
                .restrict(site(sig), ids, law.decreases.is_some())
        } else {
            body.block(&f.block, &hint)?
        };
        Ok(Program(site(sig), law, code))
    }
}

/// Only the annotated module is staged. Unsupported syntax is rejected before
/// obligations are sent to a solver.
pub fn elaborate(text: &str, profile: &Profile, imports: &[Law]) -> Result<Book> {
    Ok(elaborate_module(text, profile, imports)?.0)
}

/// Keep transparent public definitions alongside the proof book. Neither
/// an export nor a private abbreviation adds a theorem to the proof context.
pub fn elaborate_module(
    text: &str,
    profile: &Profile,
    imports: &[Law],
) -> Result<(Book, Vec<crate::Definition>)> {
    let src = syn::parse_file(text).map_err(message)?;
    elaborate_in(&src, profile, imports, None)
}

pub(super) fn elaborate_in(
    src: &syn::File,
    profile: &Profile,
    imports: &[Law],
    mut expected: Option<std::collections::BTreeMap<String, Law>>,
) -> Result<(Book, Vec<crate::Definition>)> {
    let [Item::Mod(m)] = src.items.as_slice() else {
        return Err("expected one inline proof module".into());
    };
    let marker = match m.attrs.as_slice() {
        [a] if matches!(a.meta, syn::Meta::Path(_)) => crate::language::logic::path(a.path()).ok(),
        _ => None,
    };
    if src.shebang.is_some()
        || !src.attrs.is_empty()
        || m.unsafety.is_some()
        || marker.as_deref() != Some("alaya.module")
    {
        return Err(error(m, "expected #[alaya::module]"));
    }
    let (_, items) = m
        .content
        .as_ref()
        .ok_or_else(|| error(m, "expected an inline proof module"))?;
    let expanded = super::notation::expand(items, profile, imports);
    let items = expanded.as_ref();
    let module = m.ident.to_string();
    let mut local = std::borrow::Cow::Borrowed(profile);
    let mut definitions = vec![];
    let owner = expected.is_none().then_some(module.as_str());
    for item in items {
        if let Item::Fn(f) = item
            && abbreviation(f)
            && let Some(d) = local.to_mut().declare_local(f, owner)?
        {
            definitions.push(d);
        }
    }
    let mut scope = Context::for_module(&local, imports);
    let mut book = Book {
        format: "alaya/proof/1".into(),
        module,
        programs: vec![],
        exports: vec![],
    };
    for item in items {
        let Item::Fn(f) = item else {
            return Err(error(item, "expected theorem"));
        };
        if abbreviation(f) {
            continue;
        }
        let id = format!("{}::{}", book.module, f.sig.ident);
        let p = scope.declaration(f, id.clone(), false)?;
        if let Some(required) = &mut expected {
            let Some(wanted) = required.remove(&f.sig.ident.to_string()) else {
                return Err(error(f, format!("undeclared associated law {id}")));
            };
            if !matches!(f.vis, Visibility::Public(_))
                || wanted.params != p.1.params
                || wanted.args.len() != p.1.args.len()
                || wanted.requires.len() != p.1.requires.len()
                || wanted.result != p.1.result
                || wanted.statement() != p.1.statement()
            {
                return Err(error(
                    &f.sig.ident,
                    format!("implementation does not match associated law {id}"),
                ));
            }
        }
        match f.vis {
            Visibility::Public(_) => book.exports.push(id),
            Visibility::Inherited => (),
            _ => return Err(error(f, "expected pub or a private theorem")),
        }
        scope.laws.push(p.1.clone());
        book.programs.push(p);
    }
    if let Some((name, _)) = expected.and_then(|mut laws| laws.pop_first()) {
        return Err(format!("missing associated law {name}"));
    }
    if book.programs.is_empty() && definitions.is_empty() {
        return Err("empty proof module".into());
    }
    Ok((book, definitions))
}

impl Source {
    pub fn lower(&self, profile: &Profile, imports: &[Law]) -> Result<Book> {
        Ok(self.lower_with_definitions(profile, imports)?.0)
    }

    /// Return exactly the definitions used by this book for export or replay.
    pub fn lower_with_definitions(
        &self,
        profile: &Profile,
        imports: &[Law],
    ) -> Result<(Book, Vec<crate::Definition>)> {
        let mut definitions = self
            .definitions
            .iter()
            .map(|make| make())
            .collect::<Result<Vec<_>>>()?;
        let local = profile.with_definitions(&definitions)?;
        let (book, exported) = elaborate_module(self.text, &local, imports)
            .map_err(|e| format!("{}:{e}", self.file))?;
        definitions.extend(exported);
        if book.module != self.module {
            return Err("wrong staged module".into());
        }
        Ok((book, definitions))
    }
}
