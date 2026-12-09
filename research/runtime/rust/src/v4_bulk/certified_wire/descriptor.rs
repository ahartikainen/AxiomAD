//! Integer-only public shape and admitted arithmetic descriptor encoding.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    Scalar,
    Vector(usize),
}

/// The admitted subset of the public operation enum. Unsupported operations
/// must be rejected before constructing this descriptor. Literal indices are
/// assigned in public operation order by the caller.
#[derive(Clone, Copy, Debug)]
pub enum ArithmeticOp {
    Literal(usize),
    Add(usize, usize),
    Sub(usize, usize),
    Mul(usize, usize),
    Scale(usize, usize),
    Sum(usize),
    Neg(usize),
    Square(usize),
    Reciprocal(usize),
    Divide(usize),
    Sqrt(usize),
    Fma(usize),
}

pub fn shape_code(shape: Shape) -> Option<(u64, usize)> {
    match shape {
        Shape::Scalar => Some((0, 1)),
        Shape::Vector(n) => {
            if n == 0 || n > 24 {
                None
            } else {
                Some((1, n))
            }
        }
    }
}

pub fn op_code(op: ArithmeticOp) -> (u64, u64, u64) {
    match op {
        ArithmeticOp::Literal(a) => (0, a as u64, 0),
        ArithmeticOp::Add(a, b) => (1, a as u64, b as u64),
        ArithmeticOp::Sub(a, b) => (2, a as u64, b as u64),
        ArithmeticOp::Mul(a, b) => (3, a as u64, b as u64),
        ArithmeticOp::Scale(a, b) => (4, a as u64, b as u64),
        ArithmeticOp::Sum(a) => (5, a as u64, 0),
        ArithmeticOp::Neg(a) => (6, a as u64, 0),
        ArithmeticOp::Square(a) => (7, a as u64, 0),
        ArithmeticOp::Reciprocal(a) => (8, a as u64, 0),
        ArithmeticOp::Divide(a) => (9, a as u64, 0),
        ArithmeticOp::Sqrt(a) => (10, a as u64, 0),
        ArithmeticOp::Fma(a) => (11, a as u64, 0),
    }
}

/// The boundary between value/gradient and HVP words (also radius fields).
/// Check before any slicing or float reconstruction.
pub fn output_split(active: usize, words: usize, radii: usize) -> Option<usize> {
    if active > 24 || words != 1 + 2 * active || radii != words {
        None
    } else {
        Some(1 + active)
    }
}
