//! Executable syntax. A terminator occupies the position after the last
//! statement in its block. Proof scripts and region facts live in annotations.
use crate::{
    extraction::DefinitionId,
    types::{Field, RustType, Signature},
};
use serde::{Deserialize, Serialize};

pub type Point = [usize; 2];

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Projection {
    Deref,
    Field(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Place {
    pub local: usize,
    pub projection: Vec<Projection>,
}

impl Place {
    pub fn field(&self, index: usize) -> Self {
        let mut result = self.clone();
        result.projection.push(Projection::Field(index));
        result
    }

    pub fn is_indirect(&self) -> bool {
        self.projection.first() == Some(&Projection::Deref)
    }
}

alaya_ir::tagged! {
    /// Machine operands include tests. Arithmetic has a separate instruction
    /// because its result depends on the width and the overflow mode.
    pub enum Operand {
        "int" => Int(value: String),
        "read" => Read(place: Place),
        "move" => Move(place: Place),
        "unit" => Unit,
        "eq" => Eq(a: Box<Operand>, b: Box<Operand>),
        "ne" => Ne(a: Box<Operand>, b: Box<Operand>),
        "lt" => Lt(a: Box<Operand>, b: Box<Operand>),
        "le" => Le(a: Box<Operand>, b: Box<Operand>),
        "and" => And(a: Box<Operand>, b: Box<Operand>),
        "or" => Or(a: Box<Operand>, b: Box<Operand>),
    }
}

pub fn number(value: impl std::fmt::Display) -> Operand {
    Operand::Int(value.to_string())
}

alaya_ir::tagged! {
    pub enum Constant {
        "int" => Int(value: String),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Rmw {
    Swap,
    Add,
    Sub,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Arithmetic {
    Add,
    Sub,
    Mul,
}

alaya_ir::tagged! {
    pub enum IndexBase {
        "slice" => Slice(holder: usize),
        "element" => Element(holder: usize),
        "buffer" => Buffer(pointer: Place),
    }
}

alaya_ir::tagged! {
    pub enum Statement {
        "live" => StorageLive(local: usize),
        "dead" => StorageDead(local: usize),
        "nop" => Nop,
        "assign" => Assign(destination: Place, values: Vec<Operand>),
        "is_null" => IsNull(destination: Place, source: Place),
        "cast_pointer" => CastPointer(destination: Place, source: Place),
        "is_some" => IsSome(destination: Place, source: Place),
        "read_member" => ReadMember(destination: Place, owner: Place, field: Field),
        "store_member" => StoreMember(owner: Place, field: Field, value: Operand),
        "slice_len" => SliceLen(destination: Place, holder: usize),
        "load_index" => LoadIndex(destination: Place, holder: IndexBase, index: Operand),
        "store_index" => StoreIndex(holder: IndexBase, index: Operand, value: Operand),
        "arithmetic" => Arithmetic(destination: Place, op: Arithmetic, lhs: Operand, rhs: Operand, with_overflow: bool),
        "raw" => Raw(local: usize, from: Place),
        "recover" => Recover(source: usize, destination: usize),
        "borrow" => Borrow(local: usize, from: Place),
        "lend_index" => LendIndex(destination: usize, root: usize, base: IndexBase, index: Operand),
        "borrow_prefix" => BorrowPrefix(destination: usize, source: usize),
        "pack" => Pack(source: usize),
        "unpack" => Unpack(source: usize, destination: usize),
        "transfer" => Transfer(source: usize, destination: usize),
        "marker" => Marker,
    }
}

alaya_ir::tagged! {
    pub enum LoanArgument {
        "mut" => Mutable(local: usize),
        "shared" => Shared(local: usize),
    }
}

alaya_ir::tagged! {
    pub enum RegisterResult {
        "ref" => Reference(local: usize),
        "outcome" => Outcome(dest: Place, flag: usize, dispatch: usize, cleanup: usize),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Argument {
    Value(Operand),
    Loan(LoanArgument),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Destination {
    Place(Place),
    Register(RegisterResult),
}

/// Index in the current caller's ordered import table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ImportSlot(pub usize);

alaya_ir::tagged! {
    pub enum Terminator<Callee> {
        "return" => Return,
        "resume" => Resume,
        "unreachable" => Unreachable,
        "goto" => Goto(target: usize),
        "alloc_array" => AllocArray(element: RustType, count: Operand, dest: Place, next: usize),
        "atomic_rmw" => AtomicRmw(op: Rmw, holder: usize, value: Operand, destination: Place, next: usize),
        "atomic_load" => AtomicLoad(holder: usize, destination: Place, next: usize),
        "atomic_store" => AtomicStore(holder: usize, value: Operand, next: usize),
        "copy_array" => CopyArray(source: Place, destination: Place, count: Operand, next: usize),
        "free_array" => FreeArray(element: RustType, pointer: Place, count: Operand, next: usize),
        "new_box" => NewBox(value: Operand, destination: Place, next: usize),
        "drop" => Drop(place: Place, target: usize),
        "destroy" => Destroy(callee: Callee, place: Place, target: usize),
        "load_member" => LoadMember(owner: Place, field: Field, destination: Place, next: usize),
        "assert" => Assert(test: Operand, target: usize),
        "switch" => Switch(key: Operand, cases: Vec<(Constant, usize)>, otherwise: usize),
        "call" => Call(callee: Callee, arguments: Vec<Argument>, dest: Destination, next: usize),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Block<Callee> {
    pub statements: Vec<Statement>,
    pub terminator: Terminator<Callee>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Body<Callee> {
    pub blocks: Vec<Block<Callee>>,
    pub signature: Signature,
    pub locals: Vec<RustType>,
}

/// Function pointers are closed over the import environment. Formal
/// indices use zero-based parameter order. An instance keeps both the
/// code identity and every actual operand selected by MIR.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(untagged, deny_unknown_fields)]
pub enum Callee {
    Direct(DefinitionId),
    /// A rustc-selected instantiation of an opaque pointee template.
    /// Eliminated when closing the graph, before any proof is submitted.
    Instance {
        function: DefinitionId,
        types: Vec<String>,
    },
    Formal {
        parameter: usize,
    },
    Apply {
        function: DefinitionId,
        bindings: Vec<(usize, DefinitionId)>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        specialization: Vec<crate::types::TypeArgument>,
    },
}

impl Callee {
    pub fn function(&self) -> Option<DefinitionId> {
        match self {
            Self::Direct(id)
            | Self::Apply { function: id, .. }
            | Self::Instance { function: id, .. } => Some(*id),
            Self::Formal { .. } => None,
        }
    }

    pub fn dependencies(&self) -> impl Iterator<Item = DefinitionId> + '_ {
        let bindings: &[_] = match self {
            Self::Apply { bindings, .. } => bindings,
            _ => &[],
        };
        self.function()
            .into_iter()
            .chain(bindings.iter().map(|x| x.1))
    }

    pub fn rename<E>(
        self,
        mut name: impl FnMut(DefinitionId) -> Result<DefinitionId, E>,
    ) -> Result<Self, E> {
        Ok(match self {
            Self::Direct(id) => Self::Direct(name(id)?),
            Self::Instance { function, types } => Self::Instance {
                function: name(function)?,
                types,
            },
            Self::Formal { .. } => self,
            Self::Apply {
                function,
                bindings,
                specialization,
            } => Self::Apply {
                specialization,
                function: name(function)?,
                bindings: bindings
                    .into_iter()
                    .map(|(i, id)| Ok((i, name(id)?)))
                    .collect::<Result<_, E>>()?,
            },
        })
    }
}

pub type ExtractedBody = Body<Callee>;
pub type LinkedBody = Body<ImportSlot>;

impl<Callee> Body<Callee> {
    pub fn calls(&self) -> impl Iterator<Item = &Callee> {
        self.blocks
            .iter()
            .filter_map(|block| match &block.terminator {
                Terminator::Call(callee, ..) | Terminator::Destroy(callee, ..) => Some(callee),
                _ => None,
            })
    }

    /// Rebuild only call targets. Locations, operands and control flow stay fixed.
    pub fn try_map_calls<T, E>(
        self,
        mut resolve: impl FnMut(Callee) -> Result<T, E>,
    ) -> Result<Body<T>, E> {
        use Terminator::*;
        let mut blocks = Vec::with_capacity(self.blocks.len());
        for block in self.blocks {
            let terminator = match block.terminator {
                Return => Return,
                Resume => Resume,
                Unreachable => Unreachable,
                Goto(to) => Goto(to),
                AllocArray(t, n, p, to) => AllocArray(t, n, p, to),
                AtomicRmw(op, h, v, p, to) => AtomicRmw(op, h, v, p, to),
                AtomicLoad(h, p, to) => AtomicLoad(h, p, to),
                AtomicStore(h, v, to) => AtomicStore(h, v, to),
                CopyArray(p, q, n, to) => CopyArray(p, q, n, to),
                FreeArray(t, p, n, to) => FreeArray(t, p, n, to),
                NewBox(v, p, to) => NewBox(v, p, to),
                Drop(p, to) => Drop(p, to),
                Destroy(callee, p, to) => Destroy(resolve(callee)?, p, to),
                LoadMember(r, f, d, to) => LoadMember(r, f, d, to),
                Assert(test, to) => Assert(test, to),
                Switch(key, cases, to) => Switch(key, cases, to),
                Call(callee, args, dest, to) => Call(resolve(callee)?, args, dest, to),
            };
            blocks.push(Block {
                statements: block.statements,
                terminator,
            });
        }
        Ok(Body {
            blocks,
            signature: self.signature,
            locals: self.locals,
        })
    }
}
