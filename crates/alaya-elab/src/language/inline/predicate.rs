//! Applications of exported assertions and rules. This parser is shared by
//! the marker macro and its consumer. The host resolves the operands, the
//! proof checker infers binder types from the exported declaration.
use syn::{Error, Expr, Ident, Pat, Path, Result, Stmt, Token, parse::ParseStream};

#[derive(Debug)]
pub struct Member {
    pub module: Path,
    pub name: Ident,
}

impl Member {
    fn new(mut path: Path) -> Result<Self> {
        if path.segments.len() < 2 || path.segments.iter().any(|s| !s.arguments.is_empty()) {
            return Err(Error::new_spanned(
                path,
                "expected a proof module and member",
            ));
        }
        let name = path.segments.pop().unwrap().into_value().ident;
        path.segments.pop_punct();
        Ok(Self { module: path, name })
    }
}

#[derive(Debug)]
pub struct Application {
    pub member: Member,
    pub arguments: Vec<Expr>,
}

impl Application {
    pub fn new(e: Expr) -> Result<Self> {
        if let Expr::Call(call) = &e
            && let Expr::Path(f) = &*call.func
            && f.qself.is_none()
            && f.attrs.is_empty()
            && call.attrs.is_empty()
        {
            return Ok(Self {
                member: Member::new(f.path.clone())?,
                arguments: call.args.iter().cloned().collect(),
            });
        }
        Err(Error::new_spanned(
            e,
            "expected module::predicate(arguments)",
        ))
    }
}

#[derive(Debug)]
pub enum Kind {
    Contract(Application),
    Invariant(Option<Application>),
}

#[derive(Debug)]
pub struct Annotation {
    pub binders: Vec<String>,
    pub assertion: Application,
    pub kind: Kind,
    pub clauses: Vec<super::Step>,
    pub rules: Vec<Member>,
}

impl Annotation {
    pub fn members(&self) -> impl Iterator<Item = &Member> {
        let second = match &self.kind {
            Kind::Contract(f) => Some(&f.member),
            Kind::Invariant(f) => f.as_ref().map(|f| &f.member),
        };
        std::iter::once(&self.assertion.member)
            .chain(second)
            .chain(&self.rules)
    }

    fn parse(input: ParseStream<'_>, name: &str) -> Result<Self> {
        let mut binders = Vec::new();
        let e = match input.parse::<Expr>()? {
            Expr::Closure(c)
                if c.attrs.is_empty()
                    && c.lifetimes.is_none()
                    && c.constness.is_none()
                    && c.movability.is_none()
                    && c.asyncness.is_none()
                    && c.capture.is_none()
                    && matches!(c.output, syn::ReturnType::Default) =>
            {
                for pat in c.inputs {
                    let Pat::Ident(p) = pat else {
                        return Err(Error::new_spanned(pat, "expected a ghost name"));
                    };
                    if !p.attrs.is_empty()
                        || p.by_ref.is_some()
                        || p.mutability.is_some()
                        || p.subpat.is_some()
                        || p.ident == "result"
                        || binders.contains(&p.ident.to_string())
                    {
                        return Err(Error::new_spanned(p, "expected a fresh ghost name"));
                    }
                    binders.push(p.ident.to_string());
                }
                *c.body
            }
            e => e,
        };
        let assertion = Application::new(e)?;
        input.parse::<Token![,]>()?;
        let kind = if name == "contract" {
            Kind::Contract(Application::new(input.parse()?)?)
        } else if input.peek(Token![_]) {
            input.parse::<Token![_]>()?;
            Kind::Invariant(None)
        } else {
            Kind::Invariant(Some(Application::new(input.parse()?)?))
        };
        let rules = rules(input)?;
        Ok(Self {
            binders,
            assertion,
            kind,
            clauses: Vec::new(),
            rules,
        })
    }
}

fn rules(input: ParseStream<'_>) -> Result<Vec<Member>> {
    let mut rules = Vec::new();
    while !input.is_empty() {
        input.parse::<Token![,]>()?;
        if input.is_empty() {
            break;
        }
        let member = Member::new(Path::parse_mod_style(input)?)?;
        rules.push(member);
    }
    Ok(rules)
}

/// Local assertions are ordered proof steps. They do not introduce
/// ghost parameters or change the program snapshot.
#[derive(Debug)]
pub struct Checkpoint {
    pub assertion: Application,
    pub rules: Vec<Member>,
}

impl Checkpoint {
    pub fn members(&self) -> impl Iterator<Item = &Member> {
        std::iter::once(&self.assertion.member).chain(&self.rules)
    }
}

impl syn::parse::Parse for Checkpoint {
    fn parse(input: ParseStream<'_>) -> Result<Self> {
        Ok(Self {
            assertion: Application::new(input.parse()?)?,
            rules: rules(input)?,
        })
    }
}

pub fn annotation(script: &str) -> Result<Option<Annotation>> {
    let Ok(mut block) = syn::parse_str::<syn::Block>(&format!("{{{script}}}")) else {
        return Ok(None);
    };
    let [Stmt::Macro(stmt), ..] = block.stmts.as_slice() else {
        return Ok(None);
    };
    let Some(id) = stmt.mac.path.get_ident() else {
        return Ok(None);
    };
    let name = id.to_string();
    if !matches!(name.as_str(), "contract" | "induct") {
        return Ok(None);
    }
    if !stmt.attrs.is_empty() {
        return Err(Error::new_spanned(
            stmt,
            "unexpected attribute on an assertion",
        ));
    }
    let mut header = stmt
        .mac
        .parse_body_with(|p: ParseStream<'_>| Annotation::parse(p, &name))?;
    if block.stmts.len() > 1 {
        if name != "induct" {
            return Err(Error::new_spanned(
                block,
                "a function contract must stand alone",
            ));
        }
        block.stmts.remove(0);
        let span = block.brace_token.span.open();
        header.clauses = super::parse_block(block)?;
        if header.clauses.iter().any(|step| {
            step.claim.is_some()
                || !matches!(
                    step.evidence,
                    super::Evidence::Invariant(_) | super::Evidence::Decreases(_)
                )
        }) {
            return Err(Error::new(span, "expected a loop invariant or a measure"));
        }
    }
    Ok(Some(header))
}
