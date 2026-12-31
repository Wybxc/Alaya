//! Bind proofs by the identity of a zero-sized marker, never by proximity
//! to a line of source. Elaborate only the proof language at that point.
mod predicate;
use crate::{
    Check,
    layout::Shape,
    mir::{Address, Marker},
};
use alaya_elab::{language::inline::Evidence, math::spatial};
use rustc_ast::LitKind;
use rustc_hir::{ExprKind, StmtKind, def::DefKind, def_id::LocalDefId};
use rustc_middle::ty::{self, TyCtxt};
use std::collections::HashMap;
use svr_ir::{
    annotation::{Explicit, Mode, ProofExpression as Action, ProofTerm, Site, number},
    contract::Formula,
    extraction::{DefinitionId, SourceLocation},
    types::bin,
};
use syn::{BinOp, Expr, Member, UnOp, ext::IdentExt};

pub(crate) struct Script {
    pub owner: LocalDefId,
    text: String,
    target: Option<DefinitionId>,
    libraries: Vec<String>,
    pub location: SourceLocation,
}

pub(crate) fn scripts(tcx: TyCtxt<'_>) -> Check<HashMap<LocalDefId, Script>> {
    let mut out = HashMap::new();
    for id in tcx.hir_body_owners() {
        if !matches!(tcx.def_kind(id), DefKind::Const)
            || tcx.item_name(id.to_def_id()).as_str() != "__ALAYA_SCRIPT"
            || !crate::generated_by(tcx, id, &["proof"])
        {
            continue;
        }
        let marker = tcx.local_parent(id);
        if tcx
            .opt_item_name(marker.to_def_id())
            .is_none_or(|n| n.as_str() != "__ALAYA_PROOF")
        {
            continue;
        }
        let owner = tcx.local_parent(marker);
        let mut value = tcx.hir_body_owned_by(id).value;
        let mut target = None;
        let mut libraries = Vec::new();
        if let ExprKind::Block(block, None) = value.kind {
            let types = tcx.typeck(id);
            for stmt in block.stmts {
                let StmtKind::Let(binding) = stmt.kind else {
                    return Err("missing proof target".into());
                };
                let item = binding.init.ok_or("missing proof item")?;
                if let ExprKind::AddrOf(_, _, entry) = item.kind
                    && let ExprKind::Path(ref q) = entry.kind
                    && let Some(book) = types.qpath_res(q, entry.hir_id).opt_def_id()
                    && tcx.def_kind(book) == DefKind::Const
                    && tcx.item_name(book).as_str() == "BOOK"
                    && matches!(types.expr_ty(entry).kind(), ty::Adt(def,_) if
                        crate::path(tcx,def.did()) == "alaya_elab::language::Source")
                {
                    libraries.push(crate::path(tcx, tcx.parent(book)));
                    continue;
                }
                let ExprKind::Path(ref path) = item.kind else {
                    return Err("expected a proof module or Rust function path".into());
                };
                let callee = types
                    .qpath_res(path, item.hir_id)
                    .opt_def_id()
                    .ok_or("unresolved apply_spec function")?;
                if target.is_some()
                    || !matches!(tcx.def_kind(callee), DefKind::Fn | DefKind::AssocFn)
                {
                    return Err("apply_spec requires a single Rust function".into());
                }
                target = Some(crate::identity(tcx, callee));
            }
            value = block.expr.ok_or("missing proof script")?;
        }
        let ExprKind::Lit(lit) = value.kind else {
            return Err("invalid proof marker".into());
        };
        let LitKind::Str(text, _) = lit.node else {
            return Err("invalid proof source".into());
        };
        let span = tcx.def_span(marker).source_callsite();
        let (file, line, column, _, _) = tcx.sess.source_map().span_to_location_info(span);
        let captured = file
            .as_ref()
            .and_then(|f| f.get_line(line.checked_sub(1)?))
            .map(|line| line.into_owned())
            .unwrap_or_default();
        let file = file
            .map(|s| s.name.prefer_local_unconditionally().to_string())
            .unwrap_or_default();
        if out
            .insert(
                marker,
                Script {
                    owner,
                    text: text.to_string(),
                    target,
                    libraries,
                    location: SourceLocation {
                        file,
                        line,
                        column,
                        text: captured,
                    },
                },
            )
            .is_some()
        {
            return Err("ambiguous proof marker".into());
        }
    }
    Ok(out)
}

// Proof operands do not pass through rustc's expression type checker.
// Resolve direct fields in declaration order and enforce Rust visibility
// even for numeric tuple-struct fields.
struct Scope<'a, 'tcx> {
    marker: &'a Marker,
    tcx: TyCtxt<'tcx>,
    owner: LocalDefId,
}

/// Resolve the named arguments of an abstract operation in its own
/// helper scope. No caller bindings or proof rules may cross this boundary.
pub(crate) fn operation(
    tcx: TyCtxt<'_>,
    marker: &Marker,
    script: &Script,
) -> Check<svr_ir::annotation::Assertion> {
    let annotation = alaya_elab::language::inline::predicate::annotation(&script.text)
        .map_err(|e| e.to_string())?
        .ok_or("missing operation contract")?;
    let site = Scope {
        marker,
        tcx,
        owner: script.owner,
    };
    let (value, rules) = predicate::bind(&site, script, annotation)?;
    if !matches!(value, svr_ir::annotation::Assertion::Contract(..)) || !rules.is_empty() {
        return Err("expected an abstract operation contract".into());
    }
    Ok(value)
}

impl Scope<'_, '_> {
    fn field(&self, shape: &Shape, member: &Member) -> Check<usize> {
        match (shape, member) {
            (Shape::Tuple(_), Member::Unnamed(index)) => Ok(index.index as usize),
            (
                Shape::Struct(id, _)
                | Shape::Newtype(id, _)
                | Shape::Boxed {
                    record: Some(id), ..
                },
                _,
            ) => {
                let name = match member {
                    Member::Named(ident) => ident.unraw().to_string(),
                    Member::Unnamed(index) => index.index.to_string(),
                };
                let fields = &self.tcx.adt_def(*id).non_enum_variant().fields;
                let (index, field) = fields
                    .iter()
                    .enumerate()
                    .find(|(_, field)| field.name.as_str() == name)
                    .ok_or_else(|| format!("unknown proof field `{name}`"))?;
                if !field.vis.is_accessible_from(self.owner, self.tcx) {
                    return Err(format!("private proof field `{name}`"));
                }
                Ok(index)
            }
            _ => Err("expected a tuple or struct field".into()),
        }
    }
}

fn local<'a>(site: &Scope<'a, '_>, e: &Expr) -> Check<(Address, &'a Shape, bool)> {
    match e {
        Expr::Path(x) if let Some(name) = x.path.get_ident() => {
            let (place, ty) = site
                .marker
                .bindings
                .get(&name.to_string())
                .ok_or_else(|| format!("unknown or out-of-scope binding `{name}`"))?;
            Ok((place.clone(), ty, place.is_indirect()))
        }
        Expr::Index(i) => {
            let (a, Shape::Array(fields), _) = local(site, &i.expr)? else {
                return Err("an indexed proof place requires a fixed array".into());
            };
            let Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Int(n),
                ..
            }) = &*i.index
            else {
                return Err("expected a literal array index in a proof".into());
            };
            let k = n.base10_parse::<usize>().map_err(|e| e.to_string())?;
            Ok((
                a.field(k),
                fields.get(k).ok_or("array index out of bounds in proof")?,
                false,
            ))
        }
        Expr::Field(f) => {
            let (a, shape, _) = local(site, &f.base)?;
            let index = site.field(shape, &f.member)?;
            let (_, field) = shape.field(index)?;
            Ok((a.field(index), field, false))
        }
        Expr::Paren(p) => local(site, &p.expr),
        Expr::Unary(u) if matches!(u.op, UnOp::Deref(_)) => {
            let (a, shape, reference) = local(site, &u.expr)?;
            if !reference {
                return Err("expected a live reference".into());
            }
            Ok((a, shape, false))
        }
        _ => Err("expected a visible Rust place".into()),
    }
}

// Proof operands have mathematical sorts. Sharing the scalar layout of
// bool and a small integer never permits one to stand for the other.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Int,
    Bool,
}

fn expect(site: &Scope<'_, '_>, e: &Expr, expected: Sort) -> Check<ProofTerm> {
    let (kind, value) = term(site, e)?;
    if expected != kind {
        return Err(match expected {
            Sort::Int => "expected an integer proof operand",
            Sort::Bool => "expected a boolean proof claim",
        }
        .into());
    }
    Ok(value)
}

fn term(site: &Scope<'_, '_>, e: &Expr) -> Check<(Sort, ProofTerm)> {
    use Sort::{Bool, Int};
    let int = |x| expect(site, x, Int);
    let boolean = |x| expect(site, x, Bool);
    Ok(match e {
        Expr::Lit(l) => match &l.lit {
            syn::Lit::Int(n) if n.suffix().is_empty() => (Int, number(n.base10_digits())),
            syn::Lit::Bool(b) => (Bool, number(u8::from(b.value))),
            _ => return Err("expected a mathematical integer or boolean".into()),
        },
        Expr::Paren(p) => term(site, &p.expr)?,
        Expr::Binary(expr) => {
            let (a, b) = (&*expr.left, &*expr.right);
            match expr.op {
                BinOp::Eq(_) | BinOp::Ne(_) => {
                    let (kind, x) = term(site, a)?;
                    let op = if matches!(expr.op, BinOp::Eq(_)) {
                        ProofTerm::Eq
                    } else {
                        ProofTerm::Ne
                    };
                    (Bool, bin(op, x, expect(site, b, kind)?))
                }
                BinOp::Lt(_) => (Bool, bin(ProofTerm::Lt, int(a)?, int(b)?)),
                BinOp::Le(_) => (Bool, bin(ProofTerm::Le, int(a)?, int(b)?)),
                BinOp::Gt(_) => (Bool, bin(ProofTerm::Lt, int(b)?, int(a)?)),
                BinOp::Ge(_) => (Bool, bin(ProofTerm::Le, int(b)?, int(a)?)),
                BinOp::Add(_) => (Int, bin(ProofTerm::Add, int(a)?, int(b)?)),
                BinOp::Sub(_) => (Int, bin(ProofTerm::Sub, int(a)?, int(b)?)),
                BinOp::Mul(_) => (Int, bin(ProofTerm::Mul, int(a)?, int(b)?)),
                BinOp::And(_) => (Bool, bin(ProofTerm::And, boolean(a)?, boolean(b)?)),
                BinOp::Or(_) => (Bool, bin(ProofTerm::Or, boolean(a)?, boolean(b)?)),
                _ => return Err("unsupported proof operator".into()),
            }
        }
        // Alaya's formula parser represents ==> with this logical head.
        Expr::Call(c)
            if c.args.len() == 2
                && let Expr::Macro(head) = &*c.func
                && head.mac.path.is_ident("symbol")
                && head
                    .mac
                    .parse_body::<syn::LitStr>()
                    .is_ok_and(|s| s.value() == "Imp") =>
        {
            (
                Bool,
                bin(
                    ProofTerm::Or,
                    bin(ProofTerm::Eq, boolean(&c.args[0])?, number(0)),
                    boolean(&c.args[1])?,
                ),
            )
        }
        Expr::Unary(u) if matches!(u.op, UnOp::Neg(_)) => {
            (Int, bin(ProofTerm::Sub, number(0), int(&u.expr)?))
        }
        Expr::Unary(u) if matches!(u.op, UnOp::Not(_)) => {
            (Bool, bin(ProofTerm::Eq, number(0), boolean(&u.expr)?))
        }
        _ => {
            let (a, shape, reference) = local(site, e)?;
            if reference {
                return Err("dereference a loan to read its value".into());
            }
            let kind = match shape {
                Shape::Int { .. } | Shape::Boxed { .. } | Shape::Data(_) | Shape::Projected => Int,
                Shape::Bool => Bool,
                _ => return Err("expected an integer or boolean proof operand".into()),
            };
            (kind, ProofTerm::Read(a))
        }
    })
}

fn spatial_formula(site: &Scope<'_, '_>, f: spatial::Formula<'_>) -> Check<Formula<ProofTerm>> {
    use spatial::Formula as F;
    let place = |e| {
        let (kind, value) = term(site, e)?;
        if !matches!(value, ProofTerm::Read(_)) {
            return Err(String::from(
                "expected a visible scalar place in a spatial assertion",
            ));
        }
        Ok((kind, value))
    };
    let sub = |f| spatial_formula(site, f);
    Ok(match f {
        F::Emp => Formula::Emp,
        F::Pure(p) => Formula::Pure(expect(site, &p, Sort::Bool)?),
        F::Own(x) => Formula::Own(place(x)?.1),
        F::PointsTo(x, v) => {
            let (kind, addr) = place(x)?;
            Formula::PointsTo(addr, expect(site, &v, kind)?)
        }
        F::ExistsAt(x, body) => Formula::ExistsAt(place(x)?.1, Box::new(sub(*body)?)),
        F::Sep(a, b) => bin(Formula::Sep, sub(*a)?, sub(*b)?),
        F::Either(a, b) => bin(Formula::Either, sub(*a)?, sub(*b)?),
    })
}

/// Only source descriptors cross the compiler boundary here. The regular
/// library pipeline elaborates them in the caller's catalog and checks
/// the resulting archive in the same session as the executable procedure.
pub(crate) struct LocalProofs {
    module: String,
    owner: String,
    origins: std::collections::BTreeMap<usize, SourceLocation>,
    declarations: Vec<String>,
}

impl LocalProofs {
    pub fn new(krate: &str, function: DefinitionId) -> Self {
        let module = format!("inline_{function}");
        Self {
            owner: format!("{krate}::{module}"),
            module,
            origins: Default::default(),
            declarations: vec![],
        }
    }
    fn register(
        &mut self,
        script: &Script,
        theorem: &alaya_elab::language::inline::Theorem,
    ) -> (String, String) {
        let name = format!("claim_{}", self.declarations.len());
        // Each generated declaration occupies one line after the header.
        self.origins
            .insert(self.declarations.len() + 2, script.location.clone());
        self.declarations.push(theorem.declaration(&name));
        (self.owner.clone(), name)
    }
    pub fn source(self) -> Option<alaya_elab::source::BookSource> {
        (!self.declarations.is_empty()).then(|| alaya_elab::source::BookSource {
            text: format!(
                "#[alaya::module] pub mod {} {{\n{}\n}}",
                self.module,
                self.declarations.join("\n")
            ),
            item: format!("{}::BOOK", self.owner),
            file: self.origins[&2].file.clone(),
            module: self.module,
            definitions: vec![],
            associated: None,
            local: self.origins,
        })
    }
}

pub(crate) fn bind(
    tcx: TyCtxt<'_>,
    marker: &mut Marker,
    script: &Script,
    local_proofs: &mut LocalProofs,
) -> Check<Site<svr_ir::cfg::Callee>> {
    let site = &Scope {
        marker,
        tcx,
        owner: script.owner,
    };
    let (header, steps) = if let Some(mut annotation) =
        alaya_elab::language::inline::predicate::annotation(&script.text)
            .map_err(|e| e.to_string())?
    {
        let clauses = std::mem::take(&mut annotation.clauses);
        (Some(predicate::bind(site, script, annotation)?), clauses)
    } else {
        (
            None,
            alaya_elab::language::inline::parse(&script.text).map_err(|e| e.to_string())?,
        )
    };
    let used = steps
        .iter()
        .map(|s| match &s.evidence {
            Evidence::Checkpoint(cut) => cut.members().count(),
            _ => usize::from(s.spatial_rule().is_some()),
        })
        .sum::<usize>();
    if header.is_none() && used != script.libraries.len() {
        return Err("spatial theorem must resolve to an Alaya proof module".into());
    }
    let mut libraries = script.libraries.iter();
    let mut facts: Vec<Option<ProofTerm>> = Vec::new();
    let mut checked = Vec::new();
    for step in steps {
        if let Some(e) = &step.claim
            && let Some(view) = spatial::read(e).map_err(|e| e.to_string())?
        {
            let view = spatial_formula(site, view)?;
            let proof = match &step.evidence {
                Evidence::Auto => Explicit::Spatial(view),
                Evidence::Local(theorem) if theorem.spatial => {
                    let args = theorem.arguments.iter().map(|arg| {
                        let f = spatial::assertion(arg).map_err(|e| e.to_string())?;
                        spatial_formula(site,f)
                    }).collect::<Check<Vec<_>>>()?;
                    let (owner,law) = local_proofs.register(script,theorem);
                    Explicit::Derive(owner, law, args, view)
                }
                Evidence::Rule {args,premises,..} if !args.is_empty() && premises.is_empty() => {
                    let owner = libraries.next().ok_or("unresolved proof module")?;
                    let (_,law) = step.spatial_rule().ok_or("expected module::lemma")?;
                    let inputs = args.iter().map(|arg| {
                        let f = spatial::assertion(arg).map_err(|e| e.to_string())?;
                        spatial_formula(site,f)
                    }).collect::<Check<Vec<_>>>()?;
                    Explicit::Derive(owner.clone(),law.to_owned(),inputs,view)
                }
                _ => return Err("a spatial assertion requires auto() or a proof module lemma applied to assertions".into()),
            };
            checked.push((None, Action::Explicit(proof)));
            // Ownership cannot be replayed as a reusable mathematical fact.
            facts.push(None);
            continue;
        }
        let goal = step
            .claim
            .as_ref()
            .map(|e| expect(site, e, Sort::Bool))
            .transpose()?;
        let fact = |i: usize| {
            facts
                .get(i)
                .and_then(Option::as_ref)
                .ok_or("unknown local proof")
        };
        let by = match step.evidence {
            Evidence::Checkpoint(cut) => {
                Action::Explicit(predicate::checkpoint(site, &mut libraries, *cut)?)
            }
            Evidence::Invariant(p) => {
                let f = spatial::assertion(&p).map_err(|e| e.to_string())?;
                Action::Explicit(Explicit::Invariant(spatial_formula(site, f)?))
            }
            Evidence::Decreases(r) => {
                Action::Explicit(Explicit::Decreases(expect(site, &r, Sort::Int)?))
            }
            Evidence::ApplySpec(call) => {
                let callee = script.target.ok_or("missing resolved apply_spec target")?;
                let places = call
                    .places
                    .iter()
                    .map(|expr| {
                        let (_, value) = term(site, expr)?;
                        let ProofTerm::Read(p) = value else {
                            return Err("resources expects visible scalar places".into());
                        };
                        Ok(p)
                    })
                    .collect::<Check<Vec<_>>>()?;
                return Ok(Site::ApplySpec(
                    [marker.block, marker.index],
                    std::mem::take(&mut marker.visible),
                    checked,
                    svr_ir::cfg::Callee::Direct(callee),
                    places,
                    call.inputs,
                    call.returned,
                ));
            }
            Evidence::Local(theorem) => {
                if theorem.spatial || goal.is_none() {
                    return Err("an inline theorem requires a matching local assertion".into());
                }
                let args = theorem
                    .arguments
                    .iter()
                    .map(|e| expect(site, e, Sort::Int))
                    .collect::<Check<_>>()?;
                let uses = theorem
                    .premises
                    .iter()
                    .map(|&i| fact(i).cloned())
                    .collect::<Result<_, _>>()?;
                let (owner, law) = local_proofs.register(script, &theorem);
                Action::Explicit(Explicit::Theorem(owner, law, args, uses))
            }
            Evidence::Auto => Action::Mode(Mode::Auto),
            Evidence::Hole => Action::Mode(Mode::Hole),
            Evidence::Exact(index) => {
                let known = fact(index)?;
                if goal.as_ref().is_some_and(|g| g != known) {
                    return Err("local proof does not establish this claim".into());
                }
                Action::Explicit(Explicit::Exact(known.clone()))
            }
            Evidence::Rule {
                name,
                args,
                premises,
            } => {
                let args = args
                    .iter()
                    .map(|e| expect(site, e, Sort::Int))
                    .collect::<Check<Vec<_>>>()?;
                let premises = premises
                    .into_iter()
                    .map(|p| p.map(fact).transpose().map(|x| x.cloned()))
                    .collect::<Result<Vec<_>, _>>()?;
                Action::Explicit(Explicit::Rule(name, args, premises))
            }
        };
        checked.push((goal.clone(), by));
        facts.push(goal);
    }
    if script.target.is_some() {
        return Err("unused apply_spec target".into());
    }
    let point = [marker.block, marker.index];
    let visible = std::mem::take(&mut marker.visible);
    Ok(match header {
        Some((claim, rules)) => Site::Assertion(point, visible, claim, rules, checked),
        None => Site::Proof(point, visible, checked),
    })
}
