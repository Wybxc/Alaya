//! Resolve ghost clauses using the typed expressions from the nested
//! function. All bindings use HIR identities, including renamed variants.
mod arrays;
mod exit;

use crate::layout::{Shape, rust_type};
use crate::{Check, path};
use alaya_elab::language::Associated;
use rustc_ast::LitKind;
use rustc_hir::{
    BinOpKind as B, Expr, ExprKind as E, HirId, PatKind, Stmt, StmtKind, UnOp,
    def::{CtorOf, DefKind, Res},
    def_id::{DefId, LocalDefId},
};
use rustc_middle::ty::{self, TyCtxt, TypeckResults};
use std::collections::HashMap;
use svr_ir::{
    annotation::{Assertion, LogicalApplication as Application},
    contract::{
        ExtractedClause as Clause, Formula, Logical, Predicate, PredicateSource, PublicInterface,
        Scalar,
    },
    types::{Signature, bin, scalar},
};

fn number(value: impl std::fmt::Display) -> Clause {
    Clause::Scalar(Scalar::Int(value.to_string()))
}

fn slot(index: usize) -> Clause {
    Clause::Scalar(Scalar::Slot(index))
}

fn both(a: Clause, b: Clause) -> Clause {
    Clause::Logical(bin(Logical::And, a, b))
}

fn equals(a: Clause, b: Clause) -> Check<Clause> {
    Ok(Clause::Scalar(bin(
        Scalar::Eq,
        a.into_scalar()?,
        b.into_scalar()?,
    )))
}

/// Inside a spatial formula, scalar tests denote the same bits as at
/// proof markers. Predicate applications retain their own top-level clause.
fn assertion_value(clause: Clause) -> Check<Scalar> {
    use Logical::*;
    let op = match clause {
        Clause::Scalar(v) => return Ok(v),
        Clause::Logical(op) => op,
    };
    match op {
        Not(p) => Ok(bin(
            Scalar::Eq,
            assertion_value(*p)?,
            Scalar::Int("0".into()),
        )),
        And(p, q) => Ok(bin(Scalar::And, assertion_value(*p)?, assertion_value(*q)?)),
        Or(p, q) => Ok(bin(Scalar::Or, assertion_value(*p)?, assertion_value(*q)?)),
        Iff(p, q) => Ok(bin(Scalar::Eq, assertion_value(*p)?, assertion_value(*q)?)),
        Predicate(..) => {
            Err("put a logical predicate in a separate requires or ensures clause".into())
        }
        Spatial(_) => Err("an assertion is not a scalar value".into()),
    }
}

/// A boolean field can itself be an interpreted proposition. Compare it
/// logically even inside a product of integers and booleans.
fn equality(shape: &Shape, left: Vec<Clause>, right: Vec<Clause>) -> Check<Clause> {
    fn fields(shape: &Shape, booleans: &mut Vec<bool>) {
        match shape {
            Shape::Array(xs) | Shape::Tuple(xs) | Shape::Struct(_, xs) => {
                xs.iter().for_each(|s| fields(s, booleans))
            }
            _ => booleans.push(*shape == Shape::Bool),
        }
    }
    let mut booleans = Vec::new();
    fields(shape, &mut booleans);
    if booleans.len() != left.len() || booleans.len() != right.len() {
        return Err("incompatible equality operands".into());
    }
    let mut clauses: Option<Clause> = None;
    for ((boolean, x), y) in booleans.into_iter().zip(left).zip(right) {
        let eq = if boolean {
            Clause::Logical(bin(Logical::Iff, x, y))
        } else {
            equals(x, y)?
        };
        clauses = Some(match clauses {
            None => eq,
            Some(prior) => both(prior, eq),
        });
    }
    Ok(clauses.unwrap_or_else(|| number(1)))
}

const CONTRACT_MACROS: &[&str] = &[
    "requires",
    "ensures",
    "using",
    "spatial",
    "total",
    "decreases",
];

pub(crate) fn total_owner(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<DefId> {
    if tcx.def_kind(id) != DefKind::Const
        || !crate::generated_by(tcx, id, CONTRACT_MACROS)
        || tcx.item_name(id.to_def_id()).as_str() != "__ALAYA_TOTAL"
        || !tcx
            .typeck(id)
            .expr_ty(tcx.hir_body_owned_by(id).value)
            .is_unit()
    {
        return None;
    }
    Some(tcx.parent(id.to_def_id()))
}

pub(crate) struct OperationSource {
    pub total: bool,
    pub id: LocalDefId,
    pub predicate: Option<Assertion>,
}

pub(crate) fn operation_index(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<usize> {
    helper_index(tcx, id, "__alaya_operation_")
}

pub(crate) fn resource_index(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<usize> {
    helper_index(tcx, id, "__alaya_resources_")
}

fn helper_index(tcx: TyCtxt<'_>, id: LocalDefId, prefix: &str) -> Option<usize> {
    if tcx.def_kind(id) != DefKind::Fn || !crate::generated_by(tcx, id, CONTRACT_MACROS) {
        return None;
    }
    tcx.item_name(id.to_def_id())
        .as_str()
        .strip_prefix(prefix)?
        .parse()
        .ok()
}

/// Only a stand-alone exclusive reference to a type parameter can be
/// substituted by the callback's public environment representation.
pub(crate) fn receiver(t: ty::Ty<'_>) -> Option<u32> {
    if let ty::Ref(_, inner, m) = t.kind()
        && m.is_mut()
        && let ty::Param(p) = inner.kind()
    {
        Some(p.index)
    } else {
        None
    }
}

fn callback<'tcx>(
    tcx: TyCtxt<'tcx>,
    helper: LocalDefId,
) -> Check<(&'tcx [ty::Ty<'tcx>], ty::Ty<'tcx>)> {
    let sig = tcx.fn_sig(helper).instantiate_identity().skip_binder();
    let Some((&result, inputs)) = sig.inputs().split_last() else {
        return Err("missing operation result".into());
    };
    if !matches!(inputs.first().map(|t| t.kind()), Some(ty::Ref(_, inner, m))
        if m.is_mut() && matches!(inner.kind(), ty::Tuple(fs) if !fs.is_empty()))
    {
        return Err("expected a nonempty tuple for the FnMut environment".into());
    }
    Ok((inputs, result))
}

pub(crate) struct Environment<'tcx> {
    pub parameter: usize,
    pub captures: ty::Ty<'tcx>,
    pub inputs: &'tcx [ty::Ty<'tcx>],
    pub output: ty::Ty<'tcx>,
}

fn markers(tcx: TyCtxt<'_>, root: LocalDefId) -> Vec<LocalDefId> {
    let E::Block(body, _) = tcx.hir_body_owned_by(root).value.kind else {
        return Vec::new();
    };
    body.stmts
        .iter()
        .filter_map(|stmt| {
            let StmtKind::Item(item) = stmt.kind else {
                return None;
            };
            let id = item.owner_id.def_id;
            (tcx.parent(id.to_def_id()) == root.to_def_id()).then_some(id)
        })
        .collect()
}

pub(crate) fn may_unwind(tcx: TyCtxt<'_>, root: LocalDefId) -> bool {
    markers(tcx, root).into_iter().any(|id| {
        tcx.def_kind(id) == DefKind::Const
            && crate::generated_by(tcx, id, &["may_unwind"])
            && tcx.item_name(id.to_def_id()).as_str() == "__ALAYA_MAY_UNWIND"
    })
}

/// Extract only type aliases introduced by the specialization macro.
/// The identifier selects a generic parameter, the model comes from
/// rustc's resolved type (including ordinary user-written aliases).
pub(crate) fn specializations(tcx: TyCtxt<'_>, root: LocalDefId) -> Vec<(String, LocalDefId)> {
    let mut result = Vec::new();
    for id in markers(tcx, root) {
        if tcx.def_kind(id) == DefKind::TyAlias
            && crate::generated_by(tcx, id, &["specialize"])
            && let Some(name) = tcx
                .item_name(id.to_def_id())
                .as_str()
                .strip_prefix("__AlayaSpecialize_")
        {
            result.push((name.to_owned(), id));
        }
    }
    result
}

/// Read only helpers directly introduced on this item. Querying every
/// definition from inside borrow checking can introduce a query cycle.
pub(crate) fn environments<'tcx>(
    tcx: TyCtxt<'tcx>,
    root: LocalDefId,
) -> Check<HashMap<u32, Environment<'tcx>>> {
    let mut result = HashMap::new();
    if tcx.def_kind(root) == DefKind::Closure || tcx.generics_of(root).count() == 0 {
        return Ok(result);
    }
    let args = tcx.fn_sig(root).instantiate_identity().skip_binder();
    let E::Block(body, _) = tcx.hir_body_owned_by(root).value.kind else {
        return Ok(result);
    };
    // With an outer contract the helpers live in a block so that
    // ghost-only imports cannot affect Rust method resolution.
    let helpers = body.stmts.iter().flat_map(|s| match s.kind {
        StmtKind::Expr(e) | StmtKind::Semi(e) if let E::Block(b, _) = e.kind => b.stmts,
        _ => std::slice::from_ref(s),
    });
    for stmt in helpers {
        let StmtKind::Item(item) = stmt.kind else {
            continue;
        };
        let helper = item.owner_id.def_id;
        if tcx.parent(helper.to_def_id()) == root.to_def_id()
            && let Some(i) = operation_index(tcx, helper)
            && let Some(key) = args.inputs().get(i).and_then(|t| receiver(*t))
        {
            let (params, output) = callback(tcx, helper)?;
            let env = Environment {
                parameter: i,
                captures: params[0],
                inputs: &params[1..],
                output,
            };
            if result.insert(key, env).is_some() {
                return Err("each callback needs its own type parameter".into());
            }
        }
    }
    for (i, t) in args.inputs().iter().enumerate() {
        if let Some(k) = receiver(*t)
            && result.get(&k).is_some_and(|env| env.parameter != i)
        {
            return Err("ambiguous callback receiver".into());
        }
    }
    Ok(result)
}

type Operation = (usize, PublicInterface<PredicateSource>);

pub(crate) fn operations(
    tcx: TyCtxt<'_>,
    owner: DefId,
    helpers: &HashMap<(DefId, usize), OperationSource>,
) -> Check<Vec<Operation>> {
    let mut out = vec![];
    if tcx.def_kind(owner) == DefKind::Closure {
        return Ok(out);
    }
    let signature = tcx.fn_sig(owner).instantiate_identity().skip_binder();
    for (idx, ty) in signature.inputs().iter().enumerate() {
        let source = helpers.get(&(owner, idx));
        let (inputs, output) = if ty.is_fn_ptr() {
            let op = ty.fn_sig(tcx).skip_binder();
            if op.safety().is_unsafe() || op.c_variadic() || op.abi() != rustc_abi::ExternAbi::Rust
            {
                return Err("expected a first-order safe Rust operation".into());
            }
            (op.inputs(), op.output())
        } else if let Some(helper) = source {
            if receiver(*ty).is_none() {
                return Err("an FnMut operation needs a generic &mut F receiver".into());
            }
            callback(tcx, helper.id)?
        } else {
            continue;
        };
        if inputs.iter().any(|t| t.is_fn_ptr()) || output.is_fn_ptr() {
            return Err("expected a first-order safe Rust operation".into());
        }
        let parameters = inputs
            .iter()
            .map(|t| rust_type(tcx, *t))
            .collect::<Check<_>>()?;
        let signature = Signature {
            parameters,
            result: rust_type(tcx, output)?,
            may_unwind: false,
        };
        let (requires, ensures) = if let Some(helper) = source {
            let args = inputs
                .iter()
                .map(|t| shape_of(tcx, *t))
                .collect::<Check<Vec<_>>>()?;
            let c = read(tcx, helper.id, &args, &shape_of(tcx, output)?, &signature)?;
            (c.requires, c.ensures)
        } else {
            (vec![], vec![])
        };
        out.push((
            idx,
            PublicInterface {
                heap_budget: None,
                allocation_bound: None,
                implicit_resources: false,
                signature,
                predicate: source.and_then(|s| s.predicate.clone()),
                contract: svr_ir::contract::Contract {
                    correctness: if source.is_some_and(|s| s.total) {
                        svr_ir::contract::Correctness::Total
                    } else {
                        svr_ir::contract::Correctness::Partial
                    },
                    requires,
                    ensures,
                },
            },
        ));
    }
    Ok(out)
}

pub(crate) fn functions(tcx: TyCtxt<'_>) -> Check<Vec<(DefId, LocalDefId)>> {
    let mut items = Vec::new();
    for id in tcx.iter_local_def_id() {
        if tcx.def_kind(id) != DefKind::Fn
            || tcx.item_name(id.to_def_id()).as_str() != "__alaya_contract"
            || !crate::generated_by(tcx, id, CONTRACT_MACROS)
        {
            continue;
        }
        let owner = tcx.parent(id.to_def_id());
        let helper = tcx.hir_body_owned_by(id);
        let result = tcx.typeck(id).expr_ty(helper.value);
        let ty::Adt(def, _) = result.kind() else {
            continue;
        };
        if path(tcx, def.did()) != "alaya::spec::Clauses" {
            continue;
        }
        if !matches!(tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn)
            || (tcx.generics_of(owner).count() != 0
                && environments(tcx, owner.expect_local())?.is_empty())
        {
            return Err("expected a monomorphic Rust function for an explicit contract".into());
        }
        if items.iter().any(|(f, _)| *f == owner) {
            return Err(format!("duplicate contract for {}", path(tcx, owner)));
        }
        items.push((owner, id));
    }
    Ok(items)
}

fn structural<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    if let ty::Tuple(fields) = ty.kind() {
        return fields.iter().all(|t| structural(tcx, t));
    }
    ty.is_structural_eq_shallow(tcx)
}

fn slice_input(ty: ty::Ty<'_>) -> bool {
    matches!(ty.kind(), ty::Ref(_, inner, _) if matches!(inner.kind(), ty::Slice(_)))
}

fn shape_of<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> Check<Shape> {
    if slice_input(ty) {
        Shape::of(tcx, tcx.types.usize)
    } else if let ty::Ref(_, inner, _) = ty.kind() {
        Shape::of(tcx, inner)
    } else {
        Shape::of(tcx, ty)
    }
}

#[derive(Clone)]
struct Clauses<'tcx> {
    finals: HashMap<HirId, usize>,
    post: bool,
    index: Option<usize>,
    outcome: Option<usize>,
    result: Option<HirId>,
    // A returned loan exposes an index followed by the final owner cells.
    // Dereference reads the selected cell, never the index itself.
    returned: Option<usize>,
    tcx: TyCtxt<'tcx>,
    types: &'tcx TypeckResults<'tcx>,
    bindings: HashMap<HirId, (usize, Shape)>,
}

impl<'tcx> Clauses<'tcx> {
    fn instance(&self, entry: &Expr<'tcx>, slot: DefId) -> Check<(DefId, DefId)> {
        let tcx = self.tcx;
        let trait_id = tcx.parent(slot);
        if tcx.def_kind(trait_id) != DefKind::Trait {
            return Err("expected an associated trait item".into());
        }
        let actual = ty::Instance::try_resolve(
            tcx,
            ty::TypingEnv::fully_monomorphized(),
            slot,
            self.types.node_args(entry.hir_id),
        )
        .map_err(|_| "failed to select trait implementation")?
        .ok_or("unresolved trait implementation")?;
        if actual.def_id() == slot {
            return Err("associated item has no concrete implementation".into());
        }
        Ok((tcx.parent(actual.def_id()), trait_id))
    }

    fn integers(&self, args: &'tcx [Expr<'tcx>]) -> Check<Vec<Scalar>> {
        args.iter()
            .map(|arg| {
                if !self.types.expr_ty(arg).is_integral() {
                    return Err("expected integer arguments in a mathematical application".into());
                }
                scalar(self.expr(arg)?)?.into_scalar()
            })
            .collect()
    }

    fn predicate(&self, callee: &Expr<'tcx>, inputs: &'tcx [Expr<'tcx>]) -> Check<Clause> {
        let tcx = self.tcx;
        let [entry, tuple] = inputs else {
            return Err("expected a ghost predicate".into());
        };
        let ty::FnDef(id, _) = self.types.expr_ty(callee).kind() else {
            return Err("unsupported contract call".into());
        };
        let (E::Path(ref q), E::Tup(args)) = (entry.kind, tuple.kind) else {
            return Err("expected a mathematical predicate and its arguments".into());
        };
        let slot = match (
            path(tcx, id).as_str(),
            self.types.qpath_res(q, entry.hir_id),
        ) {
            ("alaya::spec::contract::logic", Res::Def(DefKind::Fn, factory)) => {
                return Ok(Clause::Logical(Logical::Predicate(
                    PredicateSource::Item {
                        identity: crate::identity(tcx, factory),
                        path: path(tcx, factory),
                    },
                    self.integers(args)?,
                )));
            }
            ("alaya::spec::contract::predicate", Res::Def(DefKind::AssocFn, slot)) => slot,
            _ => return Err("expected a #[logic] function or qualified ghost predicate".into()),
        };
        let (implementation, trait_id) = self.instance(entry, slot)?;
        let selected = crate::declarations::binding(tcx, implementation, trait_id)?;
        let name = format!("Self.{}", tcx.item_name(slot));
        let definition = selected
            .members
            .iter()
            .find(|d| d.id == name)
            .ok_or_else(|| format!("missing ghost member {name}"))?;
        if selected.value != "Int"
            || definition.result != alaya_elab::Ty::Prop
            || definition.params != 0
            || !definition.args.iter().all(|a| a == &alaya_elab::Ty::int())
        {
            return Err(format!(
                "{name} must be a predicate on mathematical integers"
            ));
        }
        if definition.args.len() != args.len() {
            return Err(format!(
                "{name} expects {} arguments, got {}",
                definition.args.len(),
                args.len()
            ));
        }
        Ok(Clause::Logical(Logical::Predicate(
            PredicateSource::Inline(Predicate(vec![definition.clone()])),
            self.integers(args)?,
        )))
    }

    fn application(&self, item: &'tcx Expr<'tcx>) -> Check<Application<Associated>> {
        let E::Tup([owner, law, args]) = item.kind else {
            return Err("expected a proof application".into());
        };
        let E::AddrOf(_, _, entry) = owner.kind else {
            return Err("expected a reference to a proof module".into());
        };
        let E::Path(ref q) = entry.kind else {
            return Err("expected a proof module path".into());
        };
        let (E::Lit(lit), E::Tup(args)) = (law.kind, args.kind) else {
            return Err("expected a theorem name and its arguments".into());
        };
        let LitKind::Str(name, _) = lit.node else {
            return Err("expected a theorem name".into());
        };
        let tcx = self.tcx;
        let (module, expectation) = match self.types.qpath_res(q, entry.hir_id) {
            Res::Def(DefKind::Const, id)
                if tcx.item_name(id).as_str() == "BOOK"
                    && matches!(self.types.expr_ty(entry).kind(),
                        ty::Adt(def, _) if path(tcx, def.did()) == "alaya_elab::language::Source") =>
            {
                (path(tcx, tcx.parent(id)), None)
            }
            Res::Def(DefKind::AssocConst, slot)
                if tcx.item_name(slot).as_str() == format!("__ALAYA_LAW_{name}")
                    && tcx.def_kind(tcx.parent(slot)) == DefKind::Trait =>
            {
                let (implementation, trait_id) = self.instance(entry, slot)?;
                (
                    crate::declarations::owner(tcx, implementation, trait_id)?,
                    Some(crate::declarations::binding(tcx, implementation, trait_id)?),
                )
            }
            _ => return Err("#[using] needs a proof module or an associated law".into()),
        };
        let args = self.integers(args)?;
        Ok(Application(module, name.to_string(), args, expectation))
    }

    fn applications(&self, stmts: &'tcx [Stmt<'tcx>]) -> Check<Vec<Application<Associated>>> {
        if stmts.is_empty() {
            return Ok(vec![]);
        }
        if let [stmt] = stmts
            && let StmtKind::Let(binding) = stmt.kind
            && matches!(binding.pat.kind, PatKind::Wild)
            && let Some(e) = binding.init
            && let E::Tup(items) = e.kind
        {
            return items.iter().map(|item| self.application(item)).collect();
        }
        Err("unexpected statements in a contract".into())
    }

    fn is_result(&self, e: &Expr<'tcx>) -> bool {
        matches!(e.kind, E::Path(ref q)
            if matches!(self.types.qpath_res(q, e.hir_id), Res::Local(id) if self.result == Some(id)))
    }

    fn refers_to(&self, reference: &Expr<'tcx>, field: &'tcx Expr<'tcx>) -> Check<Clause> {
        if !self.post || self.returned.is_none() || !self.is_result(reference) {
            return Err(
                "refers_to requires a returned mutable reference in a postcondition".into(),
            );
        }
        let mut root = field;
        while let E::Field(parent, _) | E::Index(parent, _, _) | E::Unary(UnOp::Deref, parent) =
            root.kind
        {
            root = parent;
        }
        let E::Path(ref q) = root.kind else {
            return Err("expected a field of the input owner".into());
        };
        let Res::Local(id) = self.types.qpath_res(q, root.hir_id) else {
            return Err("expected an input owner".into());
        };
        let base = *self
            .finals
            .get(&id)
            .ok_or("expected a mutable input owner")?;
        let cell = scalar(self.expr(field)?)?;
        let Clause::Scalar(Scalar::Slot(field_slot)) = cell else {
            return Err("expected a scalar owner projection".into());
        };
        let index = field_slot
            .checked_sub(base)
            .filter(|&i| i < self.bindings[&id].1.width())
            .ok_or("expected a scalar owner projection")?;
        let result = self.bindings[&self.result.unwrap()].0;
        equals(slot(result), number(index))
    }

    fn clause(&self, e: &'tcx Expr<'tcx>) -> Check<Clause> {
        if let E::Call(callee, inputs) = e.kind
            && let ty::FnDef(id, _) = self.types.expr_ty(callee).kind()
            && let Some(head) = path(self.tcx, id).strip_prefix("alaya::spec::contract::spatial::")
        {
            let term = |e| assertion_value(scalar(self.expr(e)?)?);
            let addr = |e| {
                let value = term(e)?;
                if !matches!(value, Scalar::Slot(_)) {
                    return Err(String::from("expected a field of a borrowed parameter"));
                }
                Ok(value)
            };
            let view = |e| match self.clause(e)? {
                Clause::Logical(Logical::Spatial(f)) => Ok(f),
                _ => Err(String::from("expected a spatial formula")),
            };
            let formula = match (head, inputs) {
                ("emp", []) => Formula::Emp,
                ("own", [x]) => Formula::Own(addr(x)?),
                ("points_to", [x, v]) => Formula::PointsTo(addr(x)?, term(v)?),
                ("exists_at", [x, p]) => Formula::ExistsAt(addr(x)?, Box::new(view(p)?)),
                ("pure", [e]) => Formula::Pure(term(e)?),
                ("sep", [a, b]) => bin(Formula::Sep, view(a)?, view(b)?),
                ("either", [a, b]) => bin(Formula::Either, view(a)?, view(b)?),
                _ => return Err("unsupported spatial clause".into()),
            };
            return Ok(Clause::Logical(Logical::Spatial(formula)));
        }
        scalar(self.expr(e)?)
    }

    fn expr(&self, e: &'tcx Expr<'tcx>) -> Check<Vec<Clause>> {
        let ty = self.types.expr_ty(e);
        if slice_input(ty) {
            return Err(
                "a slice in a scalar clause must be observed through len() or is_empty()".into(),
            );
        }
        let shape = shape_of(self.tcx, ty)?;
        let one = |x| scalar(self.expr(x)?);
        let value = match e.kind {
            E::Lit(lit) => match lit.node {
                LitKind::Int(n, _) => number(shape.integer(n.get(), false)?),
                LitKind::Bool(b) => number(u8::from(b)),
                _ => return Err("unsupported contract literal".into()),
            },
            E::Path(ref q) => match self.types.qpath_res(q, e.hir_id) {
                Res::Local(id) => {
                    if self.returned.is_some() && self.result == Some(id) {
                        return Err(
                            "use *result or refers_to(result, field) for a returned loan".into(),
                        );
                    }
                    let (base, binding) = self
                        .bindings
                        .get(&id)
                        .ok_or("result is not available in a precondition")?;
                    let first = *self.finals.get(&id).unwrap_or(base);
                    return Ok((first..first + binding.width()).map(slot).collect());
                }
                Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) => {
                    let Shape::Enum(id, _) = shape else {
                        return Err("expected fieldless enum".into());
                    };
                    let variant = self.tcx.parent(ctor);
                    let tag = self
                        .tcx
                        .adt_def(id)
                        .variants()
                        .iter()
                        .position(|v| v.def_id == variant)
                        .ok_or("unknown enum variant")?;
                    number(tag)
                }
                Res::Def(DefKind::Const | DefKind::AssocConst, id)
                    if self.tcx.generics_of(id).count() == 0 =>
                {
                    let scalar = self
                        .tcx
                        .const_eval_poly(id)
                        .map_err(|_| "invalid integer constant")?
                        .try_to_scalar_int()
                        .ok_or("expected scalar constant")?;
                    number(shape.literal(scalar.to_bits(scalar.size()))?)
                }
                _ => return Err("expected a parameter, enum variant or scalar constant".into()),
            },
            E::Unary(UnOp::Deref, x)
                if let Some(cell) = self.returned
                    && self.is_result(x) =>
            {
                if !self.post {
                    return Err("result is not available in a precondition".into());
                }
                slot(cell)
            }
            E::Unary(UnOp::Deref, x) if self.types.expr_ty(x).is_ref() => return self.expr(x),
            E::Call(callee, [reference, field])
                if let ty::FnDef(id, _) = self.types.expr_ty(callee).kind()
                    && path(self.tcx, id) == "alaya::spec::contract::refers_to" =>
            {
                self.refers_to(reference, field)?
            }
            E::Call(callee, [])
                if let ty::FnDef(id, _) = self.types.expr_ty(callee).kind()
                    && path(self.tcx, id) == "alaya::spec::contract::unwound" =>
            {
                let Some(tag) = self.outcome.filter(|_| self.post) else {
                    return Err("unwound() requires a may_unwind postcondition".into());
                };
                slot(tag)
            }
            E::Call(callee, [x])
                if let ty::FnDef(id, _) = self.types.expr_ty(callee).kind()
                    && path(self.tcx, id) == "alaya::spec::contract::old" =>
            {
                if !self.post {
                    return Err("old(...) is available only in postconditions".into());
                }
                let mut entry = self.clone();
                entry.finals.clear();
                entry.post = false;
                entry
                    .bindings
                    .retain(|key, _| !self.result.is_some_and(|r| r == *key));
                return entry.expr(x);
            }
            E::Call(callee, inputs) if ty.is_bool() => self.predicate(callee, inputs)?,
            E::MethodCall(_, receiver, [], _)
                if let Some(method) = self.types.type_dependent_def_id(e.hir_id)
                    && let Some(empty) = crate::layout::length_query(self.tcx, method) =>
            {
                let E::Path(ref q) = receiver.kind else {
                    return Err("expected a slice parameter".into());
                };
                let Res::Local(id) = self.types.qpath_res(q, receiver.hir_id) else {
                    return Err("expected a slice parameter".into());
                };
                let (base, shape) = self.bindings.get(&id).ok_or("unbound length receiver")?;
                let length = if let Shape::Array(fs) = shape {
                    number(fs.len())
                } else if slice_input(self.types.expr_ty(receiver)) {
                    slot(*base)
                } else {
                    return Err("expected a slice or array parameter".into());
                };
                if empty {
                    equals(length, number(0))?
                } else {
                    length
                }
            }
            E::MethodCall(_, receiver, [], _) => {
                super::model::projection(self.tcx, self.types, e, receiver)?;
                // The checked field and its mathematical view occupy the
                // same slot. No executable method is called or assumed.
                one(receiver)?
            }
            E::Tup(fields) => {
                let mut items = Vec::new();
                for field in fields {
                    items.extend(self.expr(field)?);
                }
                return Ok(items);
            }
            E::Index(base, index, _) => {
                let Shape::Array(fields) = shape_of(self.tcx, self.types.expr_ty(base))? else {
                    return Err("expected a fixed array in an indexed clause".into());
                };
                let i = if let E::Lit(literal) = index.kind {
                    let LitKind::Int(i, _) = literal.node else {
                        return Err("expected an integer array index".into());
                    };
                    usize::try_from(i.get()).map_err(|_| "array index does not fit usize")?
                } else {
                    self.index.ok_or("expected a selected array element")?
                };
                if self.types.type_dependent_def_id(e.hir_id).is_some()
                    || self.types.expr_ty(index) != self.tcx.types.usize
                {
                    return Err("expected builtin array indexing".into());
                }
                if i >= fields.len() {
                    return Err("array index out of bounds in contract".into());
                }
                return Ok(vec![
                    self.expr(base)?
                        .get(i)
                        .ok_or("missing array element")?
                        .clone(),
                ]);
            }
            E::Field(base, _) => {
                if !self.types.expr_adjustments(base).is_empty()
                    && !self.types.expr_ty(base).is_ref()
                {
                    return Err("contract fields cannot use implicit dereferencing".into());
                }
                let index = self
                    .types
                    .opt_field_index(e.hir_id)
                    .ok_or("expected a resolved product field")?
                    .index();
                let base_shape = shape_of(self.tcx, self.types.expr_ty(base))?;
                let (start, field) = base_shape.field(index)?;
                let items = self.expr(base)?;
                return items
                    .get(start..start + field.width())
                    .map(<[_]>::to_vec)
                    .ok_or_else(|| "invalid projection".into());
            }
            E::Unary(UnOp::Neg, x) if self.types.expr_ty(x).is_integral() => {
                if let E::Lit(lit) = x.kind
                    && let LitKind::Int(n, _) = lit.node
                {
                    number(shape.integer(n.get(), true)?)
                } else {
                    Clause::Scalar(bin(
                        Scalar::Sub,
                        Scalar::Int("0".into()),
                        one(x)?.into_scalar()?,
                    ))
                }
            }
            E::Unary(UnOp::Not, x) if shape == Shape::Bool && self.types.expr_ty(x).is_bool() => {
                Clause::Logical(Logical::Not(Box::new(one(x)?)))
            }
            E::Binary(op, a, b) => {
                use B::*;
                let kind = op.node;
                let lhs = self.types.expr_ty(a);
                if lhs != self.types.expr_ty(b) || !structural(self.tcx, lhs) {
                    return Err("contracts require matching types and structural operators".into());
                }
                if matches!(kind, Eq | Ne) {
                    let eq = equality(&Shape::of(self.tcx, lhs)?, self.expr(a)?, self.expr(b)?)?;
                    if kind == Eq {
                        eq
                    } else {
                        Clause::Logical(Logical::Not(Box::new(eq)))
                    }
                } else if matches!(kind, And | Or) {
                    let code = if kind == And {
                        Logical::And
                    } else {
                        Logical::Or
                    };
                    Clause::Logical(bin(code, one(a)?, one(b)?))
                } else {
                    let code = match kind {
                        Add => Scalar::Add,
                        Sub => Scalar::Sub,
                        Mul => Scalar::Mul,
                        Lt | Gt => Scalar::Lt,
                        Le | Ge => Scalar::Le,
                        _ => return Err("unsupported contract operator".into()),
                    };
                    if !self.types.expr_ty(a).is_integral() {
                        return Err("contract arithmetic and ordering require integers".into());
                    }
                    let (x, y) = if matches!(kind, Gt | Ge) {
                        (b, a)
                    } else {
                        (a, b)
                    };
                    Clause::Scalar(bin(code, one(x)?.into_scalar()?, one(y)?.into_scalar()?))
                }
            }
            _ => return Err("unsupported contract expression".into()),
        };
        Ok(vec![value])
    }
}

pub(crate) struct Contract {
    pub decreases: Option<Scalar>,
    pub requires: Vec<Clause>,
    pub ensures: Vec<Clause>,
    pub names: Vec<String>,
    pub using: Vec<Application<Associated>>,
}

pub(crate) fn read<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: LocalDefId,
    args: &[Shape],
    result: &Shape,
    signature: &Signature,
) -> Check<Contract> {
    let body = tcx.hir_body_owned_by(id);
    let E::Block(block, _) = body.value.kind else {
        return Err("malformed predicate".into());
    };
    let Some(Expr {
        kind: E::Struct(_, fields, _),
        ..
    }) = block.expr
    else {
        return Err("expected contract clauses".into());
    };
    if body.params.len() != args.len() + 1 {
        return Err("wrong contract arity".into());
    }
    let returns_ref = signature.result.is_reference();
    // The logical output has an additional tag in front of the Rust
    // return place when both exits are observable. Keep the exact order
    // of Svr.Rust.Signature.outputs, including zero-width Rust results.
    let inputs = args.iter().map(Shape::width).sum::<usize>();
    let result_start = inputs + usize::from(signature.may_unwind);
    let mut ctx = Clauses {
        tcx,
        types: tcx.typeck(id),
        bindings: HashMap::new(),
        finals: HashMap::new(),
        post: true,
        index: None,
        outcome: signature.may_unwind.then_some(inputs),
        result: None,
        returned: None,
    };
    let mut base = 0;
    let mut tail = result_start + result.width();
    let mut out = None;
    let mut names = Vec::new();
    for (index, (param, shape)) in body
        .params
        .iter()
        .zip(args.iter().chain([result]))
        .enumerate()
    {
        let PatKind::Binding(_, ident, name, None) = param.pat.kind else {
            return Err("expected a simple argument binding".into());
        };
        let ty = ctx.types.node_type(param.pat.hir_id);
        if shape_of(tcx, ty)? != *shape {
            return Err("contract parameter type differs from executable".into());
        }
        if index == args.len() {
            if name.name.as_str() != "result" {
                return Err("expected result as last argument".into());
            }
            out = Some(ident);
            if ty.is_ref() != returns_ref {
                return Err("return mode differs from executable".into());
            }
            base = result_start;
            ctx.result = out;
        } else {
            if ty.is_ref() && !slice_input(ty) {
                ctx.finals.insert(ident, tail);
                tail += shape.width();
            }
            shape.labels(&name.name.to_string(), &mut names);
        }
        ctx.bindings.insert(ident, (base, shape.clone()));
        base += shape.width();
    }
    let parse = |key: &str, ctx: &Clauses<'tcx>| -> Check<Vec<Clause>> {
        let f = fields
            .iter()
            .find(|f| f.ident.name.as_str() == key)
            .ok_or("missing clause list")?;
        let E::Array(es) = f.expr.kind else {
            return Err("expected literal clauses".into());
        };
        es.iter().map(|e| ctx.checked(e)).collect()
    };
    let ensures = if returns_ref {
        // Keep declaration-order indices in the public clauses. The typed
        // signature restricts the possible indices to compatible subobjects.
        if ctx.finals.len() != 1 || result.width() != 1 || tail <= base {
            return Err("a returned loan requires one nonempty owner".into());
        }
        let mut clauses = Vec::new();
        for cell in base..tail {
            ctx.returned = Some(cell);
            clauses.push(parse("ensures", &ctx)?);
        }
        select_result(base - 1, clauses)?
    } else {
        let mut clauses = parse("ensures", &ctx)?;
        if let Some(tag) = ctx.outcome {
            exit::check(&mut clauses, tag, result.width());
        }
        clauses
    };
    ctx.returned = None;
    ctx.post = false;
    ctx.finals.clear();
    ctx.bindings.remove(&out.ok_or("missing result argument")?);
    let requires = parse("requires", &ctx)?;
    // The measure is evaluated in the entry context, like a precondition.
    // No result, updated referent or local from the function is visible.
    let (decreases, stmts) = match block.stmts {
        [rest @ .., last]
            if let StmtKind::Let(binding) = last.kind
                && let PatKind::Binding(_, _, ident, None) = binding.pat.kind
                && ident.name.as_str() == "__alaya_decreases"
                && let Some(e) = binding.init
                && operation_index(tcx, id).is_none() =>
        {
            if !ctx.types.expr_ty(e).is_integral() {
                return Err("a recursive decreases clause requires an integer".into());
            }
            (Some(ctx.checked(e)?.into_scalar()?), rest)
        }
        stmts => (None, stmts),
    };
    // An operation may declare its own termination requirement. Only
    // consume the marker if it belongs to this exact generated helper.
    let using = match stmts {
        [first, rest @ ..]
            if let StmtKind::Item(item) = first.kind
                && operation_index(tcx, id).is_some()
                && total_owner(tcx, item.owner_id.def_id) == Some(id.to_def_id()) =>
        {
            ctx.applications(rest)?
        }
        stmts => ctx.applications(stmts)?,
    };
    Ok(Contract {
        decreases,
        requires,
        ensures,
        names,
        using,
    })
}

/// A returned loan encodes the field number at the result slot, followed
/// by every owner cell. Share clauses that are independent of the choice.
pub(crate) fn select_result(index: usize, clauses: Vec<Vec<Clause>>) -> Check<Vec<Clause>> {
    let row = clauses.first().ok_or("expected a nonempty owner")?;
    let mut out = Vec::new();
    for (i, clause) in row.iter().enumerate() {
        if clauses.iter().all(|other| other[i] == *clause) {
            out.push(clause.clone());
            continue;
        }
        if matches!(clause, Clause::Logical(Logical::Spatial(_))) {
            return Err(
                "name the owner field directly in a spatial postcondition on a returned loan"
                    .into(),
            );
        }
        let selected = clauses
            .iter()
            .enumerate()
            .map(|(j, row)| {
                let chosen = Clause::Scalar(bin(
                    Scalar::Eq,
                    Scalar::Slot(index),
                    Scalar::Int(j.to_string()),
                ));
                both(chosen, row[i].clone())
            })
            .reduce(|a, b| Clause::Logical(bin(Logical::Or, a, b)))
            .ok_or("missing returned field")?;
        out.push(selected);
    }
    Ok(out)
}
