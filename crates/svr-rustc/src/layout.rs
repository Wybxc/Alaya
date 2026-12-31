//! Rust types are read from rustc's layout query. Shape is the separate
//! view used by mathematical clauses, source bindings and literal checking.
mod owned;
use crate::{Check, path};
pub(crate) use owned::{boxed, nominal};
use rustc_abi::{Endian, Primitive, TagEncoding, Variants};
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, Ty, TyCtxt, TypingEnv};
use svr_ir::types::{Field, Integer, Layout, RustType, TypeKind};

/// Rustc resolves the platform-specific aliases (such as AtomicUsize)
/// before layout. Keep the atomic wrapper in SVR, but project its
/// mathematical contents to the corresponding integer.
pub(crate) fn atomic<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let ty::Adt(def, args) = t.kind() else {
        return None;
    };
    tcx.is_diagnostic_item(rustc_span::sym::Atomic, def.did())
        .then(|| args.type_at(0))
}

/// Identify the inherent slice operations, including a borrow of a fixed
/// array coerced to a slice by rustc. A same-named trait method is unrelated.
pub(crate) fn length_query(tcx: TyCtxt<'_>, id: DefId) -> Option<bool> {
    let len = tcx.lang_items().slice_len_fn()?;
    if id == len {
        Some(false)
    } else if tcx.parent(id) == tcx.parent(len)
        && tcx
            .opt_item_name(id)
            .is_some_and(|s| s.as_str() == "is_empty")
    {
        Some(true)
    } else {
        None
    }
}

/// The finite-product representation enumerates the elements and may
/// branch on every position. Bound expansion before allocating any
/// vectors, including when a large array occurs behind a reference.
fn array_len<'tcx>(tcx: TyCtxt<'tcx>, n: ty::Const<'tcx>) -> Check<usize> {
    let count = n
        .try_to_target_usize(tcx)
        .ok_or("expected a concrete array length")?;
    if count > 1024 {
        return Err("fixed array exceeds the 1024-field expansion budget".into());
    }
    Ok(count as usize)
}

fn ordinal_enum<'tcx>(tcx: TyCtxt<'tcx>, def: ty::AdtDef<'tcx>) -> bool {
    def.is_enum()
        && !def.has_dtor(tcx)
        && !def.variants().is_empty()
        && def.variants().iter().all(|v| v.fields.is_empty())
        && def
            .discriminants(tcx)
            .all(|(i, d)| d.val == i.index() as u128)
}

/// A field's declaration index is independent of its offset in memory.
pub(crate) fn rust_type<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Check<RustType> {
    rust_type_in(tcx, TypingEnv::fully_monomorphized(), ty)
}

/// Retain the function's generic bounds when asking rustc for a layout.
/// In particular `Box<T>` is thin only when `T` is known to be sized.
pub(crate) fn rust_type_in<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    ty: Ty<'tcx>,
) -> Check<RustType> {
    if tcx.data_layout.endian != Endian::Little || tcx.data_layout.pointer_size().bits() != 64 {
        return Err("SVR currently requires a little-endian 64-bit target".into());
    }
    let info = tcx
        .layout_of(env.as_query_input(ty))
        .map_err(|_| format!("unknown Rust layout {ty}"))?;
    let layout = Layout {
        size: info.size.bytes(),
        align: info.align.bytes(),
    };
    let field = |(i, t): (usize, Ty<'tcx>)| -> Check<Field> {
        let offset = info.fields.offset(i).bytes();
        let child = rust_type_in(tcx, env, t)?;
        if offset % child.layout.align != 0 || layout.align < child.layout.align {
            return Err(format!("{ty}: unaligned packed fields are unsupported"));
        }
        Ok(Field { offset, ty: child })
    };
    let kind = match ty.kind() {
        _ if let Some((inner, nullable)) = boxed(tcx, ty) => {
            if layout.size != 8 || layout.align != 8 {
                return Err("expected a thin owned pointer".into());
            }
            let payload = (inner.is_integral() || inner.is_bool())
                .then(|| rust_type_in(tcx, env, inner).map(Box::new))
                .transpose()?;
            TypeKind::Boxed(owned::nominal(tcx, inner)?, nullable, payload)
        }
        _ if let Some(inner) = atomic(tcx, ty) => {
            let word = rust_type_in(tcx, env, inner)?;
            let TypeKind::Int(k) = word.kind else {
                return Err(format!("expected an atomic integer, got {ty}"));
            };
            if word.layout.size != layout.size || layout.size > 8 || layout.align != layout.size {
                return Err(format!("unsupported atomic layout {ty}"));
            }
            TypeKind::Atomic(k)
        }
        ty::Bool => TypeKind::Bool,
        ty::Never => TypeKind::Never,
        ty::FnPtr(..) => TypeKind::Operation,
        ty::Int(i) => TypeKind::Int(match i {
            ty::IntTy::I8 => Integer::I8,
            ty::IntTy::I16 => Integer::I16,
            ty::IntTy::I32 => Integer::I32,
            ty::IntTy::I64 => Integer::I64,
            ty::IntTy::I128 => Integer::I128,
            ty::IntTy::Isize => Integer::Isize,
        }),
        ty::Uint(i) => TypeKind::Int(match i {
            ty::UintTy::U8 => Integer::U8,
            ty::UintTy::U16 => Integer::U16,
            ty::UintTy::U32 => Integer::U32,
            ty::UintTy::U64 => Integer::U64,
            ty::UintTy::U128 => Integer::U128,
            ty::UintTy::Usize => Integer::Usize,
        }),
        // The ABI is structural, with offsets queried on the closure itself.
        // Call targets still use rustc's code identity, never a tuple cast.
        ty::Closure(_, args) => TypeKind::Tuple(
            args.as_closure()
                .upvar_tys()
                .iter()
                .enumerate()
                .map(field)
                .collect::<Check<_>>()?,
        ),
        ty::Array(el, n) if el.is_integral() || el.is_bool() => {
            let count = array_len(tcx, n)?;
            if count != info.fields.count() {
                return Err("array length differs from layout".into());
            }
            let offsets = (0..count).map(|i| info.fields.offset(i).bytes()).collect();
            TypeKind::Array(Box::new(rust_type_in(tcx, env, el)?), offsets)
        }
        ty::Tuple(xs) => TypeKind::Tuple(xs.iter().enumerate().map(field).collect::<Check<_>>()?),
        ty::Adt(def, args) if def.is_struct() => {
            let fs = def
                .non_enum_variant()
                .fields
                .iter()
                .map(|f| {
                    tcx.try_normalize_erasing_regions(env, f.ty(tcx, args))
                        .map_err(|_| format!("{ty}: cannot resolve field type"))
                })
                .collect::<Check<Vec<_>>>()?;
            if def.has_dtor(tcx) && def.repr().packed() {
                return Err(format!("{ty}: Drop needs an aligned record"));
            }
            TypeKind::Struct(
                if args.is_empty() {
                    path(tcx, def.did())
                } else {
                    owned::nominal(tcx, ty)?
                },
                fs.into_iter()
                    .enumerate()
                    .map(field)
                    .collect::<Check<_>>()?,
                def.has_dtor(tcx),
            )
        }
        ty::Adt(def, args) if args.is_empty() && ordinal_enum(tcx, def) => {
            let signed = match &info.variants {
                Variants::Multiple {
                    tag,
                    tag_encoding: TagEncoding::Direct,
                    tag_field,
                    ..
                } if info.fields.offset(tag_field.index()).bytes() == 0
                    && tag.size(&tcx) == info.size =>
                {
                    match tag.primitive() {
                        // rustc may lower two consecutive tags to the boolean ABI.
                        Primitive::Bool if def.variants().len() == 2 => false,
                        Primitive::Int(_, sign) => sign.is_signed(),
                        _ => return Err(format!("{ty}: unsupported tag primitive")),
                    }
                }
                Variants::Single { .. } if layout.size == 0 => false,
                _ => return Err(format!("{ty}: unsupported discriminant representation")),
            };
            TypeKind::Enum(path(tcx, def.did()), def.variants().len(), signed)
        }
        ty::Ref(_, inner, m) if m.is_mut() => match inner.kind() {
            ty::Slice(t) if t.is_integral() => {
                TypeKind::Slice(Box::new(rust_type_in(tcx, env, t)?))
            }
            _ => TypeKind::Mutable(Box::new(rust_type_in(tcx, env, inner)?)),
        },
        ty::Ref(_, inner, _) => TypeKind::Shared(Box::new(rust_type_in(tcx, env, inner)?)),
        ty::RawPtr(inner, m) if inner.is_integral() || inner.is_bool() => {
            TypeKind::DataPtr(m.is_mut(), Box::new(rust_type_in(tcx, env, inner)?))
        }
        _ => return Err(format!("unsupported Rust type {ty}")),
    };
    Ok(RustType { kind, layout })
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) enum Shape {
    Int {
        bits: u64,
        signed: bool,
    },
    Bool,
    Enum(DefId, usize),
    Projected,
    Data(RustType),
    Boxed {
        nullable: bool,
        record: Option<DefId>,
        payload: Option<RustType>,
        fields: Vec<Option<Field>>,
    },
    Newtype(DefId, Box<Self>),
    Array(Vec<Self>),
    Tuple(Vec<Self>),
    Struct(DefId, Vec<Self>),
}

impl Shape {
    pub fn of<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Check<Self> {
        Self::in_env(tcx, TypingEnv::fully_monomorphized(), ty)
    }

    pub(crate) fn in_env<'tcx>(
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        ty: Ty<'tcx>,
    ) -> Check<Self> {
        Ok(match ty.kind() {
            _ if let Some((inner, nullable)) = boxed(tcx, ty) => {
                let (record, fields) = owned::fields(tcx, env, inner)?;
                Self::Boxed {
                    nullable,
                    record,
                    payload: (inner.is_integral() || inner.is_bool())
                        .then(|| rust_type_in(tcx, env, inner))
                        .transpose()?,
                    fields,
                }
            }
            _ if let Some(inner) = atomic(tcx, ty) => return Self::in_env(tcx, env, inner),
            ty::Bool => Self::Bool,
            // A diverging terminator never initializes this local.
            ty::Never | ty::FnPtr(..) => Self::Tuple(vec![]),
            ty::Int(_) | ty::Uint(_) => {
                let layout = tcx
                    .layout_of(env.as_query_input(ty))
                    .map_err(|_| format!("unknown integer layout {ty}"))?;
                Self::Int {
                    bits: layout.size.bits(),
                    signed: matches!(ty.kind(), ty::Int(_)),
                }
            }
            ty::RawPtr(inner, _) if inner.is_integral() || inner.is_bool() => {
                Self::Data(rust_type_in(tcx, env, inner)?)
            }
            ty::Closure(id, args) => Self::Struct(
                id,
                args.as_closure()
                    .upvar_tys()
                    .iter()
                    .map(|t| Self::in_env(tcx, env, t))
                    .collect::<Check<_>>()?,
            ),
            ty::Array(el, n) if el.is_integral() || el.is_bool() => {
                let len = array_len(tcx, n)?;
                Self::Array(vec![Self::in_env(tcx, env, el)?; len])
            }
            ty::Tuple(xs) => Self::Tuple(
                xs.iter()
                    .map(|x| Self::in_env(tcx, env, x))
                    .collect::<Check<_>>()?,
            ),
            ty::Adt(def, args) if def.is_struct() => {
                let fs = def
                    .non_enum_variant()
                    .fields
                    .iter()
                    .map(|f| {
                        let field = tcx
                            .try_normalize_erasing_regions(env, f.ty(tcx, args))
                            .map_err(|_| format!("{ty}: cannot resolve field type"))?;
                        Self::in_env(tcx, env, field)
                    })
                    .collect::<Check<Vec<_>>>()?;
                match fs.as_slice() {
                    [inner @ Self::Int { signed: true, .. }] if !def.has_dtor(tcx) => {
                        Self::Newtype(def.did(), Box::new(inner.clone()))
                    }
                    _ => Self::Struct(def.did(), fs),
                }
            }
            ty::Adt(def, args) if args.is_empty() && ordinal_enum(tcx, def) => {
                Self::Enum(def.did(), def.variants().len())
            }
            _ => {
                return Err(format!("unsupported Rust type {ty}"));
            }
        })
    }

    pub fn width(&self) -> usize {
        match self {
            Self::Array(fields) | Self::Tuple(fields) | Self::Struct(_, fields) => {
                fields.iter().map(Self::width).sum()
            }
            _ => 1,
        }
    }

    pub fn field(&self, index: usize) -> Check<(usize, &Self)> {
        if let Self::Newtype(_, inner) = self
            && index == 0
        {
            return Ok((0, inner));
        }
        let (Self::Array(fields) | Self::Tuple(fields) | Self::Struct(_, fields)) = self else {
            return Err("expected a product field".into());
        };
        let field = fields.get(index).ok_or("invalid tuple field")?;
        Ok((fields[..index].iter().map(Self::width).sum(), field))
    }

    pub fn labels(&self, name: &str, out: &mut Vec<String>) {
        if let Self::Array(fields) | Self::Tuple(fields) | Self::Struct(_, fields) = self {
            for (i, ty) in fields.iter().enumerate() {
                if matches!(self, Self::Array(_)) {
                    ty.labels(&format!("{name}[{i}]"), out);
                } else {
                    ty.labels(&format!("{name}.{i}"), out);
                }
            }
        } else {
            out.push(name.to_owned());
        }
    }

    pub fn literal(&self, v: u128) -> Check<String> {
        match self {
            Self::Int { bits, signed: true } => {
                let shift = 128 - bits;
                Ok((((v << shift) as i128) >> shift).to_string())
            }
            Self::Int { signed: false, .. } | Self::Bool | Self::Enum(..) => Ok(v.to_string()),
            Self::Newtype(_, inner) => inner.literal(v),
            Self::Data(_)
            | Self::Projected
            | Self::Boxed { .. }
            | Self::Array(_)
            | Self::Tuple(_)
            | Self::Struct(..) => Err("expected a scalar literal".into()),
        }
    }

    /// HIR retains a source magnitude even if rustc's overflow lint was
    /// disabled. Accept the extra signed magnitude only under unary minus.
    pub fn integer(&self, magnitude: u128, negative: bool) -> Check<String> {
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
            format!("-{magnitude}")
        } else {
            magnitude.to_string()
        })
    }
}
