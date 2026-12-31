//! Compiler type identity and layout. A contract can restrict a value
//! without changing its Rust type, field offsets or allocation size.
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Field {
    pub offset: u64,
    pub ty: RustType,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Integer {
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

alaya_ir::tagged! {
    pub enum TypeKind {
        "int" => Int(name: Integer),
        "atomic" => Atomic(name: Integer),
        "bool" => Bool,
        "never" => Never,
        "operation" => Operation,
        "slice" => Slice(element: Box<RustType>, shared: bool),
        "element_loan" => ElementLoan(root: Box<RustType>, element: Box<RustType>, optional: bool),
        "projected" => Projected(owner: String, element: String, optional: bool),
        "box" => Boxed(pointee: String, nullable: bool, payload: Option<Box<RustType>>),
        "enum" => Enum(path: String, variants: usize, signed: bool),
        "array" => Array(element: Box<RustType>, offsets: Vec<u64>),
        "tuple" => Tuple(fields: Vec<Field>),
        "struct" => Struct(path: String, fields: Vec<Field>, destructor: bool),
        "mut" => Mutable(pointee: Box<RustType>),
        "shared" => Shared(pointee: Box<RustType>),
        "addr" => DataPtr(writable: bool, element: Box<RustType>),
        "raw" => Raw(pointee: Box<RustType>),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustType {
    pub kind: TypeKind,
    pub layout: Layout,
}

impl RustType {
    pub fn is_reference(&self) -> bool {
        matches!(self.kind, TypeKind::Mutable(_) | TypeKind::Shared(_))
    }
}

/// Concrete scalar argument selected by an operation's typed signature.
/// Preserve its index and declaration name when comparing Cargo reports.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TypeArgument {
    pub index: usize,
    pub name: String,
    pub model: String,
}

/// Parameter order is the MIR order, starting at local 1. Local 0 is
/// always the result. The private locals follow the parameters.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Signature {
    pub parameters: Vec<RustType>,
    pub result: RustType,
    /// An exit tag precedes the returned resource observations.
    pub may_unwind: bool,
}

pub fn bin<T, R>(op: fn(Box<T>, Box<T>) -> R, a: T, b: T) -> R {
    op(Box::new(a), Box::new(b))
}

pub fn scalar<T>(values: Vec<T>) -> Result<T, String> {
    let [v] = <[T; 1]>::try_from(values).map_err(|_| "expected one scalar operand")?;
    Ok(v)
}
