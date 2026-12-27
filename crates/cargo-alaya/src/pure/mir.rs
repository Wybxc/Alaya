//! Translate the acyclic, by-value fragment of rustc MIR. No source
//! pattern, theorem name or handwritten semantics for a particular function.
use super::contract;
use super::layout::{Shape, bin, number, scalar, slot};
use crate::{Check, diagnostics::FunctionSite, path};
use rustc_hir::{
    def::DefKind,
    def_id::{DefId, LocalDefId},
};
use rustc_middle::{
    mir::{
        self, AggregateKind, BasicBlock, BinOp, Operand, Place, ProjectionElem, Rvalue as R,
        StatementKind as S, TerminatorKind as T, UnOp,
    },
    ty::{TyCtxt, TypingEnv},
};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, hash_map::Entry};

/// A DefId is local to one compiler invocation. The DefPathHash contains
/// both the disambiguated crate and item identities. Only compare hashes
/// produced by this Cargo check, never across stored artifacts.
fn identity(tcx: TyCtxt<'_>, id: DefId) -> String {
    let key = tcx.def_path_hash(id);
    format!(
        "{:016x}{:016x}",
        key.stable_crate_id().as_u64(),
        key.local_hash().as_u64()
    )
}

struct Frame<'tcx, 'lib> {
    tcx: TyCtxt<'tcx>,
    body: &'tcx mir::Body<'tcx>,
    offsets: Vec<usize>,
    shapes: Vec<Shape>,
    library: &'lib HashMap<DefId, usize>,
}

impl<'tcx> Frame<'tcx, '_> {
    fn place(&self, p: Place<'tcx>) -> Check<(usize, &Shape)> {
        let mut start = self.offsets[p.local.index()];
        let mut shape = &self.shapes[p.local.index()];
        for projection in p.projection {
            let ProjectionElem::Field(field, _) = projection else {
                return Err("only tuple projections are supported".into());
            };
            let (offset, item) = shape.field(field.index())?;
            start += offset;
            shape = item;
        }
        Ok((start, shape))
    }

    fn operand(&self, op: &Operand<'tcx>) -> Check<Vec<Value>> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                let (base, shape) = self.place(*p)?;
                Ok(slot(base, shape))
            }
            Operand::Constant(c) => {
                let shape = Shape::of(self.tcx, c.const_.ty())?;
                if shape.width() == 0 {
                    return Ok(vec![]);
                }
                if matches!(shape, Shape::Enum(_, 1)) {
                    return Ok(vec![number(0)]);
                }
                let v = c
                    .const_
                    .try_eval_bits(self.tcx, TypingEnv::fully_monomorphized())
                    .ok_or("expected a scalar constant")?;
                Ok(vec![shape.literal(v)?])
            }
            _ => Err("unsupported MIR operand".into()),
        }
    }

    fn rhs(&self, r: &R<'tcx>, dest: &Shape) -> Check<Vec<Value>> {
        let one = |op| scalar(self.operand(op)?);
        let expr = match r {
            R::Use(op, _) => return self.operand(op),
            R::UnaryOp(UnOp::Not, op) if *dest == Shape::Bool => bin("eq", one(op)?, number(0)),
            R::UnaryOp(UnOp::Neg, op) => bin("sub", number(0), one(op)?),
            R::BinaryOp(op, args) => {
                use BinOp::*;
                let a = one(&args.0)?;
                let b = one(&args.1)?;
                let result = match op {
                    Eq => bin("eq", a, b),
                    Ne => bin("ne", a, b),
                    Le => bin("le", a, b),
                    Lt => bin("lt", a, b),
                    Ge => bin("le", b, a),
                    Gt => bin("lt", b, a),
                    Add | AddWithOverflow => bin("add", a, b),
                    Sub | SubWithOverflow => bin("sub", a, b),
                    Mul | MulWithOverflow => bin("mul", a, b),
                    BitAnd if *dest == Shape::Bool => bin("and", a, b),
                    BitOr if *dest == Shape::Bool => bin("or", a, b),
                    _ => return Err(format!("unsupported MIR binary operator {op:?}")),
                };
                if matches!(op, AddWithOverflow | SubWithOverflow | MulWithOverflow) {
                    // Lean requires the mathematical result to fit on every
                    // assignment. Only on those paths is the flag false.
                    return Ok(vec![result, number(0)]);
                }
                result
            }
            R::Aggregate(kind, ops) => match &**kind {
                AggregateKind::Tuple => {
                    let mut xs = Vec::new();
                    for op in ops {
                        xs.extend(self.operand(op)?);
                    }
                    return Ok(xs);
                }
                AggregateKind::Adt(id, variant, ..)
                    if ops.is_empty() && matches!(dest, Shape::Enum(owner,_) if id==owner) =>
                {
                    number(variant.index())
                }
                _ => return Err("unsupported aggregate in pure function".into()),
            },
            R::Discriminant(p) => {
                let (base, shape) = self.place(*p)?;
                if !matches!(shape, Shape::Enum(..)) {
                    return Err("expected an enum discriminant".into());
                }
                scalar(slot(base, shape))?
            }
            _ => return Err(format!("unsupported pure MIR instruction {r:?}")),
        };
        Ok(vec![expr])
    }

    // A join can be reached under different stores. Keep both paths and
    // reject excessive expansion instead of dropping any proof obligations.
    fn block(
        &self,
        id: BasicBlock,
        stack: &mut Vec<BasicBlock>,
        budget: &mut usize,
    ) -> Check<Value> {
        if stack.contains(&id) {
            return Err("loops are not supported in pure functions".into());
        }
        let block = &self.body.basic_blocks[id];
        *budget = budget
            .checked_sub(block.statements.len() + 1)
            .ok_or("pure MIR exceeds the finite path budget")?;
        // The artifact crosses a bounded JSON decoder. Diagnose deep
        // programs at the frontend before constructing a nested value.
        let cost = |b: BasicBlock| {
            let node = &self.body.basic_blocks[b];
            let writes = node
                .statements
                .iter()
                .filter(|s| matches!(s.kind, S::Assign(_)))
                .count();
            writes
                + match &node.terminator.kind {
                    T::SwitchInt { targets, .. } => targets.iter().count(),
                    _ => 1,
                }
        };
        if stack.iter().copied().map(cost).sum::<usize>() + cost(id) > 96 {
            return Err("pure MIR path is too deep".into());
        }
        stack.push(id);
        let mut next = |target| self.block(target, stack, budget);
        let mut code = match &block.terminator.kind {
            T::Return => json!(["return"]),
            T::Unreachable => json!(["unreachable"]),
            T::Goto { target, .. } => next(*target)?,
            T::Assert {
                cond,
                expected,
                target,
                ..
            } => {
                let test = bin(
                    "eq",
                    scalar(self.operand(cond)?)?,
                    number(u8::from(*expected)),
                );
                instruction("assert", vec![test, next(*target)?])
            }
            T::SwitchInt { discr, targets } => {
                let key = scalar(self.operand(discr)?)?;
                let shape = Shape::of(self.tcx, discr.ty(self.body, self.tcx))?;
                let mut rest = next(targets.otherwise())?;
                for (v, t) in targets.iter() {
                    let test = bin("eq", key.clone(), shape.literal(v)?);
                    rest = instruction("branch", vec![test, next(t)?, rest]);
                }
                rest
            }
            T::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } => {
                let (callee, _) = func
                    .const_fn_def()
                    .ok_or("indirect call in pure function")?;
                let idx = if callee.is_local() {
                    json!(
                        self.library
                            .get(&callee)
                            .ok_or("forward call in pure function")?
                    )
                } else {
                    json!(identity(self.tcx, callee))
                };
                let mut operands = Vec::new();
                for arg in args {
                    operands.extend(self.operand(&arg.node)?);
                }
                let (base, _) = self.place(*destination)?;
                instruction(
                    "call",
                    vec![idx, Value::Array(operands), json!(base), next(*target)?],
                )
            }
            _ => {
                return Err(format!(
                    "unsupported control flow in pure function: {:?}",
                    block.terminator.kind
                ));
            }
        };
        stack.pop();
        for statement in block.statements.iter().rev() {
            let assignment = match &statement.kind {
                S::Assign(a) => a,
                S::StorageLive(_) | S::StorageDead(_) | S::Nop => continue,
                _ => return Err(format!("unsupported MIR statement {:?}", statement.kind)),
            };
            let (base, shape) = self.place(assignment.0)?;
            let values = self.rhs(&assignment.1, shape)?;
            if values.len() != shape.width() {
                return Err("assignment width mismatch".into());
            }
            code = instruction("assign", vec![json!(base), Value::Array(values), code]);
        }
        Ok(code)
    }
}

fn instruction(tag: &str, mut args: Vec<Value>) -> Value {
    args.insert(0, Value::String(tag.into()));
    Value::Array(args)
}

fn lower(
    tcx: TyCtxt<'_>,
    id: DefId,
    helper: LocalDefId,
    lib: &HashMap<DefId, usize>,
) -> Check<(Value, Option<FunctionSite>)> {
    let body = tcx.optimized_mir(id);
    let shapes = body
        .local_decls
        .iter()
        .map(|l| Shape::of(tcx, l.ty))
        .collect::<Check<Vec<_>>>()?;
    let args = &shapes[1..=body.arg_count];
    let contract::Contract {
        requires,
        ensures,
        names,
        using,
    } = contract::read(tcx, helper, args, &shapes[0])?;
    let mut inputs = vec![];
    let mut outputs = vec![];
    let mut locals = vec![];
    let mut offsets = vec![0; shapes.len()];
    for (idx, shape) in args.iter().enumerate() {
        offsets[idx + 1] = inputs.len();
        shape.bounds(&mut inputs);
    }
    offsets[0] = inputs.len();
    shapes[0].bounds(&mut outputs);
    for (idx, shape) in shapes.iter().enumerate().skip(1 + body.arg_count) {
        offsets[idx] = inputs.len() + outputs.len() + locals.len();
        shape.bounds(&mut locals);
    }
    let frame = Frame {
        tcx,
        body,
        shapes,
        offsets,
        library: lib,
    };
    let program = frame.block(mir::START_BLOCK, &mut vec![], &mut 4096)?;
    Ok((
        json!({"name":path(tcx,id),"inputs":inputs,"outputs":outputs,"locals":locals,
        "requires":requires,"ensures":ensures,"using":using,"body":program}),
        FunctionSite::capture(tcx, id, names),
    ))
}

pub(crate) fn collect(
    tcx: TyCtxt<'_>,
    report: &mut Value,
    requested: Option<&BTreeSet<String>>,
) -> Check<()> {
    let mut sites = BTreeMap::new();
    let functions = contract::functions(tcx)?;
    let mut pending: Vec<_> = functions
        .iter()
        .copied()
        .filter(|(id, _)| requested.is_none_or(|ids| ids.contains(&identity(tcx, *id))))
        .collect();
    let helpers: HashMap<_, _> = functions.into_iter().collect();
    let mut lib: HashMap<_, _> = pending
        .iter()
        .enumerate()
        .map(|(i, (id, _))| (*id, i))
        .collect();
    let mut output = vec![];
    let mut external = BTreeMap::new();
    let mut ids = vec![];
    // A dependency can contain unrelated contracts outside the supported
    // fragment. Follow local calls from the requested roots and only lower
    // reachable functions. The linker orders all bodies across crates.
    while let Some(&(id, helper)) = pending.get(output.len()) {
        for block in tcx.optimized_mir(id).basic_blocks.iter() {
            let T::Call { func, .. } = &block.terminator.kind else {
                continue;
            };
            let (callee, generics) = func
                .const_fn_def()
                .ok_or("indirect call in pure function")?;
            if !generics.is_empty() || tcx.def_kind(callee) != DefKind::Fn {
                return Err(format!(
                    "{}: expected a direct call to a monomorphic function",
                    path(tcx, id)
                ));
            }
            if !callee.is_local() {
                external.insert(identity(tcx, callee), path(tcx, callee));
            } else if let Entry::Vacant(slot) = lib.entry(callee) {
                let Some(&helper) = helpers.get(&callee) else {
                    return Err(format!(
                        "{}: call to {} needs a local #[spec] contract",
                        path(tcx, id),
                        path(tcx, callee)
                    ));
                };
                slot.insert(pending.len());
                pending.push((callee, helper));
            }
        }
        let (f, site) =
            lower(tcx, id, helper, &lib).map_err(|e| format!("{}: {e}", path(tcx, id)))?;
        if let Some(site) = site {
            sites.insert(path(tcx, id), site);
        }
        ids.push(identity(tcx, id));
        output.push(f);
    }
    if !ids.is_empty() {
        report["function_ids"] = json!(ids);
    }
    if !external.is_empty() {
        report["external_functions"] = json!(external);
    }
    report["functions"] = Value::Array(output);
    report["function_sites"] = json!(sites);
    Ok(())
}
