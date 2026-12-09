use crate::{
    finite, length, width, CompileOptions, Error, Operation, Plan, Result, Shape, ELEMENT_LIMIT,
    NODE_LIMIT,
};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_GRAPH: AtomicU64 = AtomicU64::new(1);

/// Opaque graph-local handle. Handles from other graphs are rejected even if
/// their numeric register positions happen to match.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct NodeId {
    graph: u64,
    index: usize,
}

#[derive(Debug)]
pub(crate) enum Op {
    Input(bool),
    Constant(Vec<f64>),
    Unary(Operation, usize),
    Binary(Operation, usize, usize),
    Broadcast(usize),
    Gather(usize, Vec<usize>),
    Scatter(usize, Vec<usize>),
    MatVec(usize, Vec<f64>),
}
impl Op {
    pub(crate) fn code(&self) -> Operation {
        match self {
            Self::Input(_) => Operation::Input,
            Self::Constant(_) => Operation::Constant,
            Self::Unary(op, _) | Self::Binary(op, _, _) => *op,
            Self::Broadcast(_) => Operation::Broadcast,
            Self::Gather(..) => Operation::Gather,
            Self::Scatter(..) => Operation::Scatter,
            Self::MatVec(..) => Operation::MatVec,
        }
    }
}
#[derive(Debug)]
pub(crate) struct Node {
    pub(crate) shape: Shape,
    pub(crate) op: Op,
}

/// Owned real-valued SSA graph. Nodes are shape-checked as they are appended.
/// Inputs can be declared anywhere; the compiler maps them to a prefix for
/// the existing backends, preserving declaration order and active coordinates.
/// There is deliberately no implicit scalar/vector broadcasting.
#[derive(Debug)]
pub struct Graph {
    id: u64,
    pub(crate) nodes: Vec<Node>,
    elements: usize,
    metadata: usize,
}
impl Default for Graph {
    fn default() -> Self {
        Self::new()
    }
}
impl Graph {
    pub fn new() -> Self {
        let id = loop {
            let current = NEXT_GRAPH.load(Ordering::Relaxed);
            let next = current
                .checked_add(1)
                .expect("graph identifier space exhausted");
            if NEXT_GRAPH
                .compare_exchange_weak(current, next, Ordering::Relaxed, Ordering::Relaxed)
                .is_ok()
            {
                break current;
            }
        };
        Self {
            id,
            nodes: Vec::new(),
            elements: 0,
            metadata: 0,
        }
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
    pub(crate) fn index(&self, id: NodeId) -> Result<usize> {
        if id.graph == self.id && id.index < self.nodes.len() {
            Ok(id.index)
        } else {
            Err(Error::ForeignNode)
        }
    }
    pub fn shape(&self, id: NodeId) -> Result<Shape> {
        Ok(self.nodes[self.index(id)?].shape)
    }
    pub fn operation(&self, id: NodeId) -> Result<Operation> {
        Ok(self.nodes[self.index(id)?].op.code())
    }
    fn capacity(&self, shape: Shape, metadata: usize) -> Result<()> {
        let n = width(shape)?;
        if self.nodes.len() >= NODE_LIMIT {
            return Err(Error::ResourceLimit("graph nodes"));
        }
        if n > ELEMENT_LIMIT - self.elements {
            return Err(Error::ResourceLimit("graph elements"));
        }
        if metadata > ELEMENT_LIMIT - self.metadata {
            return Err(Error::ResourceLimit("graph metadata"));
        }
        Ok(())
    }
    fn push(&mut self, shape: Shape, op: Op, metadata: usize) -> Result<NodeId> {
        self.capacity(shape, metadata)?;
        let id = NodeId {
            graph: self.id,
            index: self.nodes.len(),
        };
        self.elements += width(shape)?;
        self.metadata += metadata;
        self.nodes.push(Node { shape, op });
        Ok(id)
    }
    /// Active runtime input: included in derivative directions and results.
    pub fn variable(&mut self, shape: Shape) -> Result<NodeId> {
        self.push(shape, Op::Input(true), 0)
    }
    /// Inactive runtime input: held fixed during differentiation, but may vary between calls.
    pub fn data(&mut self, shape: Shape) -> Result<NodeId> {
        self.push(shape, Op::Input(false), 0)
    }
    /// Immutable data captured in the compiled plan, including signed zeros.
    pub fn constant(&mut self, shape: Shape, values: &[f64]) -> Result<NodeId> {
        length(values, width(shape)?, "constant")?;
        self.capacity(shape, values.len())?;
        finite(values, "constant")?;
        self.push(shape, Op::Constant(values.to_vec()), values.len())
    }
    pub fn literal(&mut self, value: f64) -> Result<NodeId> {
        self.constant(Shape::Scalar, &[value])
    }
    pub fn unary(&mut self, op: Operation, x: NodeId) -> Result<NodeId> {
        use Operation::*;
        let i = self.index(x)?;
        let s = self.nodes[i].shape;
        let out = match op {
            Neg | Square | Reciprocal | Exp | Log | Sigmoid | Softplus => s,
            Sqrt if s == Shape::Scalar => s,
            Sqrt => return Err(Error::Shape("sqrt currently requires a scalar")),
            DividePacked if s == Shape::Vector(2) => Shape::Scalar,
            FmaPacked if s == Shape::Vector(3) => Shape::Scalar,
            DividePacked | FmaPacked => {
                return Err(Error::Shape(
                    "packed arithmetic requires the exact coordinate count",
                ))
            }
            Sum => Shape::Scalar,
            Softmax | LogSumExp if matches!(s, Shape::Vector(_)) => {
                if op == Softmax {
                    s
                } else {
                    Shape::Scalar
                }
            }
            Softmax | LogSumExp => return Err(Error::Shape("operation requires a vector")),
            _ => return Err(Error::InvalidOperation(op)),
        };
        self.push(out, Op::Unary(op, i), 0)
    }
    pub fn binary(&mut self, op: Operation, x: NodeId, y: NodeId) -> Result<NodeId> {
        let a = self.index(x)?;
        let b = self.index(y)?;
        let (sx, sy) = (self.nodes[a].shape, self.nodes[b].shape);
        let out = match op {
            Operation::Add | Operation::Sub | Operation::Mul if sx == sy => sx,
            Operation::Scale if sx == Shape::Scalar => sy,
            Operation::Add | Operation::Sub | Operation::Mul => {
                return Err(Error::Shape("elementwise operands must have equal shapes"))
            }
            Operation::Scale => return Err(Error::Shape("scale requires a scalar first operand")),
            _ => return Err(Error::InvalidOperation(op)),
        };
        self.push(out, Op::Binary(op, a, b), 0)
    }
    pub fn broadcast(&mut self, x: NodeId, n: usize) -> Result<NodeId> {
        let i = self.index(x)?;
        if self.nodes[i].shape != Shape::Scalar {
            return Err(Error::Shape("broadcast requires a scalar"));
        }
        self.push(Shape::Vector(n), Op::Broadcast(i), n)
    }
    pub fn gather(&mut self, x: NodeId, indices: &[usize]) -> Result<NodeId> {
        let i = self.index(x)?;
        let Shape::Vector(n) = self.nodes[i].shape else {
            return Err(Error::Shape("gather requires a vector"));
        };
        let out = Shape::Vector(indices.len());
        self.capacity(out, indices.len())?;
        if indices.iter().any(|&j| j >= n) {
            return Err(Error::Shape("gather index out of bounds"));
        }
        self.push(out, Op::Gather(i, indices.to_vec()), indices.len())
    }
    /// Scatter-add, including repeated destination indices.
    pub fn scatter(&mut self, x: NodeId, n: usize, indices: &[usize]) -> Result<NodeId> {
        let i = self.index(x)?;
        let Shape::Vector(m) = self.nodes[i].shape else {
            return Err(Error::Shape("scatter requires a vector"));
        };
        let out = Shape::Vector(n);
        self.capacity(out, indices.len())?;
        if indices.len() != m || indices.iter().any(|&j| j >= n) {
            return Err(Error::Shape("scatter index count or range"));
        }
        self.push(out, Op::Scatter(i, indices.to_vec()), indices.len())
    }
    pub fn matvec(&mut self, x: NodeId, rows: usize, matrix: &[f64]) -> Result<NodeId> {
        let i = self.index(x)?;
        let Shape::Vector(cols) = self.nodes[i].shape else {
            return Err(Error::Shape("matvec requires a vector"));
        };
        let out = Shape::Vector(rows);
        self.capacity(out, matrix.len())?;
        if rows.checked_mul(cols) != Some(matrix.len()) {
            return Err(Error::Shape("row-major matrix extent"));
        }
        finite(matrix, "matrix")?;
        self.push(out, Op::MatVec(i, matrix.to_vec()), matrix.len())
    }
    pub fn compile(&self, output: NodeId) -> Result<Plan> {
        self.compile_with(output, CompileOptions::default())
    }
    pub fn compile_with(&self, output: NodeId, options: CompileOptions) -> Result<Plan> {
        Plan::compile(self, self.index(output)?, options)
    }
}
macro_rules! unary_methods {
    ($($name:ident => $op:ident),+ $(,)?) => { impl Graph { $(
        pub fn $name(&mut self, x: NodeId) -> Result<NodeId> { self.unary(Operation::$op, x) }
    )+ } };
}
unary_methods! { neg => Neg, square => Square, reciprocal => Reciprocal, sqrt => Sqrt,
exp => Exp, log => Log, sigmoid => Sigmoid, softplus => Softplus, divide_packed => DividePacked,
fma_packed => FmaPacked, sum => Sum, softmax => Softmax, log_sum_exp => LogSumExp }
macro_rules! binary_methods {
    ($($name:ident => $op:ident),+ $(,)?) => { impl Graph { $(
        pub fn $name(&mut self, x: NodeId, y: NodeId) -> Result<NodeId> { self.binary(Operation::$op, x, y) }
    )+ } };
}
binary_methods! { add => Add, sub => Sub, mul => Mul, scale => Scale }
