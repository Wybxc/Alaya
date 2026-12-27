//! Flatten products into adjacent scalar slots. Signed constants and
//! switch labels use the selected target's integer width.
use crate::Check;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, Ty, TyCtxt, TypingEnv};
use serde_json::{Value, json};

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Shape {
    Int { bits: u64, signed: bool },
    Bool,
    Enum(DefId, usize),
    Newtype(DefId, Box<Self>),
    Tuple(Vec<Self>),
}

impl Shape {
    pub fn of<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Check<Self> {
        Ok(match ty.kind() {
            ty::Bool => Self::Bool,
            ty::Int(_) | ty::Uint(_) => {
                let layout = tcx
                    .layout_of(TypingEnv::fully_monomorphized().as_query_input(ty))
                    .map_err(|_| format!("unknown integer layout {ty}"))?;
                Self::Int {
                    bits: layout.size.bits(),
                    signed: matches!(ty.kind(), ty::Int(_)),
                }
            }
            ty::Tuple(xs) => {
                Self::Tuple(xs.iter().map(|x| Self::of(tcx, x)).collect::<Check<_>>()?)
            }
            ty::Adt(def, args)
                if def.is_struct()
                    && args.is_empty()
                    && !def.has_dtor(tcx)
                    && def.non_enum_variant().fields.len() == 1 =>
            {
                let only = def.non_enum_variant().fields.iter().next().unwrap();
                let field = tcx
                    .try_normalize_erasing_regions(
                        TypingEnv::fully_monomorphized(),
                        only.ty(tcx, args),
                    )
                    .map_err(|_| format!("{ty}: cannot resolve the field type"))?;
                if !matches!(field.kind(), ty::Int(_)) {
                    return Err(format!("{ty}: expected a single signed integer field"));
                }
                Self::Newtype(def.did(), Box::new(Self::of(tcx, field)?))
            }
            ty::Adt(def, args)
                if def.is_enum()
                    && args.is_empty()
                    && !def.has_dtor(tcx)
                    && !def.variants().is_empty()
                    && def.variants().iter().all(|v| v.fields.is_empty())
                    && def
                        .discriminants(tcx)
                        .all(|(i, d)| d.val == i.index() as u128) =>
            {
                Self::Enum(def.did(), def.variants().len())
            }
            _ => {
                return Err(format!(
                    "unsupported type {ty} in pure function. Expected integers, booleans, tuples or fieldless enums with consecutive tags from zero"
                ));
            }
        })
    }

    pub fn width(&self) -> usize {
        match self {
            Self::Tuple(fields) => fields.iter().map(Self::width).sum(),
            _ => 1,
        }
    }

    /// A boolean field can be an interpreted proposition. Compare it
    /// logically even when nested inside a product of integers and booleans.
    pub fn equality(&self, left: Vec<Value>, right: Vec<Value>) -> Check<Value> {
        fn operations(shape: &Shape, out: &mut Vec<&'static str>) {
            match shape {
                Shape::Tuple(fields) => fields.iter().for_each(|s| operations(s, out)),
                Shape::Bool => out.push("iff"),
                _ => out.push("eq"),
            }
        }
        let mut ops = Vec::new();
        operations(self, &mut ops);
        if ops.len() != left.len() || ops.len() != right.len() {
            return Err("incompatible equality operands".into());
        }
        Ok(ops
            .into_iter()
            .zip(left)
            .zip(right)
            .map(|((op, x), y)| bin(op, x, y))
            .reduce(|x, y| bin("and", x, y))
            .unwrap_or_else(|| number(1)))
    }

    pub fn field(&self, index: usize) -> Check<(usize, &Self)> {
        if let Self::Newtype(_, inner) = self
            && index == 0
        {
            return Ok((0, inner));
        }
        let Self::Tuple(fields) = self else {
            return Err("expected a product field".into());
        };
        let field = fields.get(index).ok_or("invalid tuple field")?;
        Ok((fields[..index].iter().map(Self::width).sum(), field))
    }

    pub fn labels(&self, name: &str, out: &mut Vec<String>) {
        if let Self::Tuple(fields) = self {
            for (i, ty) in fields.iter().enumerate() {
                ty.labels(&format!("{name}.{i}"), out);
            }
        } else {
            out.push(name.to_owned());
        }
    }

    pub fn bounds(&self, ranges: &mut Vec<Value>) {
        match self {
            Self::Int { bits, signed: true } => {
                let n = 1u128 << (bits - 1);
                ranges.push(json!([format!("-{n}"), (n - 1).to_string()]));
            }
            Self::Int {
                bits,
                signed: false,
            } => {
                let high = u128::MAX >> (128 - bits);
                ranges.push(json!(["0", high.to_string()]));
            }
            Self::Bool => ranges.push(json!(["0", "1"])),
            Self::Enum(_, n) => ranges.push(json!(["0", (n - 1).to_string()])),
            Self::Newtype(_, inner) => inner.bounds(ranges),
            Self::Tuple(xs) => xs.iter().for_each(|x| x.bounds(ranges)),
        }
    }

    pub fn literal(&self, v: u128) -> Check<Value> {
        match self {
            Self::Int { bits, signed: true } => {
                let shift = 128 - bits;
                Ok(number(((v << shift) as i128) >> shift))
            }
            Self::Int { signed: false, .. } | Self::Bool | Self::Enum(..) => Ok(number(v)),
            Self::Newtype(_, inner) => inner.literal(v),
            Self::Tuple(_) => Err("a tuple is not a scalar".into()),
        }
    }

    /// HIR retains a source magnitude even if rustc's overflow lint was
    /// disabled. Accept the extra signed magnitude only under unary minus.
    pub fn integer(&self, magnitude: u128, negative: bool) -> Check<Value> {
        let Self::Int { bits, signed } = self else {
            return Err("expected an integer literal".into());
        };
        let max = if *signed {
            (1u128 << (bits - 1)) - u128::from(!negative)
        } else {
            u128::MAX >> (128 - bits)
        };
        if magnitude > max || (negative && !signed) {
            return Err("contract literal is outside its Rust type's range".into());
        }
        Ok(if negative {
            number(format!("-{magnitude}"))
        } else {
            number(magnitude)
        })
    }
}

pub(super) fn number(value: impl std::fmt::Display) -> Value {
    json!(["int", value.to_string()])
}

pub(super) fn slot(base: usize, shape: &Shape) -> Vec<Value> {
    (base..base + shape.width())
        .map(|i| json!(["slot", i]))
        .collect()
}

pub(super) fn scalar(values: Vec<Value>) -> Check<Value> {
    let [v] = <[Value; 1]>::try_from(values).map_err(|_| "expected one scalar operand")?;
    Ok(v)
}

pub(super) fn bin(op: &str, a: Value, b: Value) -> Value {
    Value::Array(vec![Value::String(op.into()), a, b])
}
