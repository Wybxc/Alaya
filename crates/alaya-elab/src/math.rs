//! Mathematical declarations and the profile shared with proof programs.
//! Only the supplied catalog, its registered constructors and lexical
//! binders participate in mathematical name resolution.
use crate::logic::{Scope, argument, error, message};
mod emit;
mod local;
mod recursion;
pub use local::LocalDefinitions;
#[doc(hidden)]
pub mod formula;
#[doc(hidden)]
pub mod spatial;
pub use emit::quote_definition;

use crate::{Catalog, Constant, Definition, Result, Theorem, Ty};
use serde::Deserialize;
use syn::{Expr, ItemFn, ReturnType, Signature, Stmt};

pub type DefinitionFactory = fn() -> Result<Definition>;

/// The same mathematical input is available to the descriptor factory
/// and to the compiler driver. No rule or proof is introduced by a source.
#[doc(hidden)]
pub struct Source {
    pub id: &'static str,
    pub kind: &'static str,
    pub catalog: &'static str,
    pub definitions: &'static [DefinitionFactory],
    pub file: &'static str,
    pub text: &'static str,
}

impl Source {
    /// Factories can also be invoked directly by Rust solvers. Reject
    /// recursive imports before following them back into the same factory.
    pub fn profile(&self, mut db: Catalog) -> Result<Profile> {
        if self.definitions.is_empty() {
            return Ok(Profile::new(db));
        }
        thread_local! {
            static STACK: std::cell::RefCell<Vec<&'static str>> = const { std::cell::RefCell::new(Vec::new()) };
        }
        struct Pop;
        impl Drop for Pop {
            fn drop(&mut self) {
                STACK.with_borrow_mut(|s| s.pop());
            }
        }
        if STACK.with_borrow(|s| s.contains(&self.id)) {
            return Err(format!("cyclic mathematical definition {}", self.id));
        }
        STACK.with_borrow_mut(|s| s.push(self.id));
        let _frame = Pop;
        for make in self.definitions {
            db.declare(&make()?)?;
        }
        Ok(Profile::new(db))
    }
}

#[derive(Debug, Clone, Deserialize)]
pub struct Profile {
    /// Authority for this name and its denotation stays with the verifier.
    pub interpretation: String,
    pub catalog: Catalog,
    pub families: Vec<Family>,
    pub covers: Vec<Cover>,
    pub composition: Vec<CompositionRule>,
    /// Imported bodies guide expected types for `unfold`. They never
    /// grant a rule and cannot be supplied by deserializing a profile.
    #[serde(skip)]
    pub definitions: Vec<Definition>,
    #[serde(skip)]
    pub local: LocalDefinitions,
}

/// Relation heads guide elaboration. The checker grants access independently.
#[derive(Debug, Clone, Deserialize)]
pub struct CompositionRule {
    pub left: String,
    pub right: String,
    pub result: String,
    pub rule: String,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Cover {
    pub id: String,
    pub premises: usize,
    pub cases: Vec<(String, usize)>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Family {
    pub id: String,
    pub cases: Vec<Constructor>,
    pub principle: String,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Constructor {
    pub id: String,
    pub label: String,
    pub fields: usize,
    pub recursive: Vec<usize>,
}

pub use alaya_ir::program::Site;

impl Profile {
    /// Extend a private copy so a failed or repeated declaration cannot
    /// affect another proof module using the same verifier-selected basis.
    pub fn with_definitions(
        &self,
        definitions: &[Definition],
    ) -> Result<std::borrow::Cow<'_, Self>> {
        if definitions.is_empty() {
            return Ok(std::borrow::Cow::Borrowed(self));
        }
        let mut local = self.clone();
        for declaration in definitions {
            local.catalog.declare(declaration)?;
        }
        local.definitions.extend_from_slice(definitions);
        Ok(std::borrow::Cow::Owned(local))
    }

    /// A catalog without extra induction, elimination or calculation syntax.
    pub fn new(catalog: Catalog) -> Self {
        Self {
            interpretation: String::new(),
            catalog,
            families: vec![],
            covers: vec![],
            composition: vec![],
            definitions: vec![],
            local: LocalDefinitions::default(),
        }
    }

    /// Read one pure declaration in the same scope as a proof signature.
    pub fn definition(&self, id: &str, source: &str) -> Result<Definition> {
        let f: ItemFn = syn::parse_str(source).map_err(message)?;
        if !f.attrs.is_empty() {
            return Err(error(&f, "unexpected declaration attributes"));
        }
        let [Stmt::Expr(expr, None)] = f.block.stmts.as_slice() else {
            return Err(error(&f.block, "expected one mathematical expression"));
        };
        self.definition_ast(id, &f.sig, expr)
    }

    fn signature_scope(&self, sig: &Signature) -> Result<(Scope<'_>, Ty)> {
        let mut scope = Scope {
            aliases: vec![],
            profile: self,
            params: vec![],
            vars: vec![],
        };
        scope.signature(sig)?;
        for input in &sig.inputs {
            let (name, ty) = argument(input)?;
            scope.push(name, scope.ty(ty)?)?;
        }
        let ReturnType::Type(_, ty) = &sig.output else {
            return Err(error(sig, "missing mathematical return type"));
        };
        let result = scope.ty(ty)?;
        Ok((scope, result))
    }

    /// Add an abstract symbol to this elaboration profile. The signature
    /// supplies a type only. A verifier must still interpret each symbol.
    pub fn declare_signature(&mut self, id: &str, sig: &Signature) -> Result<()> {
        let (scope, result) = self.signature_scope(sig)?;
        let constant = Constant {
            id: id.into(),
            params: scope.params.len(),
            ty: scope
                .vars
                .into_iter()
                .rev()
                .fold(result, |b, (_, a)| a.arrow(b)),
        };
        self.catalog.check_signature(&constant)?;
        self.catalog.constants.push(constant);
        Ok(())
    }

    /// Elaborate an existing Rust syntax tree, preserving the original
    /// expression spans for clients such as attribute macros.
    pub fn definition_ast(&self, id: &str, sig: &Signature, expr: &Expr) -> Result<Definition> {
        let (scope, result) = self.signature_scope(sig)?;
        let body = match expr {
            Expr::Match(m) => recursion::structural(&scope, id, m, &result)?,
            _ => scope.value(expr, Some(&result))?.1,
        };
        Ok(Definition::new(
            id,
            scope.params.len(),
            scope.vars.into_iter().map(|(_, t)| t).collect(),
            result,
            body,
        ))
    }

    /// Close a proposition over its mathematical arguments in declaration order.
    pub fn goal(&self, id: &str, source: &str) -> Result<Theorem> {
        self.definition(id, source)?.into_theorem()
    }
}
