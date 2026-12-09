//! Public, experimental AD facade over the existing V3 and V4 executors.
//!
//! No new differentiation engine is introduced. This crate and its lowering
//! adapters are tested, not formally refined. See the upstream maturity registry
//! for the precise scope of existing native proofs.
#![forbid(unsafe_code)]

mod dense;
mod graph;
mod plan;
mod registry;

pub use axiomad_v2::v4_bulk::{
    AbsoluteTolerance, CertifiedGradient, CertifiedHvp, CertifiedWorkspace, ErrorRadius,
    LeanVerifier, Shape,
};
pub use dense::{DenseMatrix, MAX_DENSE_ENTRIES, MAX_DENSE_SWEEPS};
pub use graph::{Graph, NodeId};
pub use plan::{Hvp, InputLayout, Plan, ValueGradient, ValueJvp, ValueVjp, Workspace};
pub use registry::{Backend, CompileOptions, ExecutionPolicy, Method, Operation, OperationInfo};

pub mod prelude {
    pub use crate::{Backend, CompileOptions, ExecutionPolicy, Graph, NodeId, Operation, Shape};
}

/// Errors from the facade are distinct from backend-specific rejections.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    ForeignNode,
    Shape(&'static str),
    InvalidOperation(Operation),
    NonFinite(&'static str),
    ResourceLimit(&'static str),
    UnsupportedPolicy {
        backend: Backend,
        policy: ExecutionPolicy,
    },
    UnsupportedOperation {
        operation: Operation,
        backend: Backend,
        policy: ExecutionPolicy,
    },
    UnsupportedMethod(Method),
    VerifierRequired,
    Length {
        argument: &'static str,
        expected: usize,
        actual: usize,
    },
    Backend {
        backend: Backend,
        message: String,
    },
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ForeignNode => write!(f, "node does not belong to this graph"),
            Self::Shape(s) => write!(f, "shape error: {s}"),
            Self::InvalidOperation(op) => write!(
                f,
                "invalid operation for builder method: {}",
                op.info().name
            ),
            Self::NonFinite(s) => write!(f, "nonfinite {s}"),
            Self::ResourceLimit(s) => write!(f, "resource limit: {s}"),
            Self::UnsupportedPolicy { backend, policy } => {
                write!(f, "{backend:?} does not support {policy:?}")
            }
            Self::UnsupportedOperation {
                operation,
                backend,
                policy,
            } => write!(
                f,
                "{} is unsupported by {backend:?}/{policy:?}",
                operation.info().name
            ),
            Self::UnsupportedMethod(m) => write!(f, "unsupported differentiation method: {m:?}"),
            Self::VerifierRequired => {
                write!(f, "certified execution requires an explicit Lean verifier")
            }
            Self::Length {
                argument,
                expected,
                actual,
            } => write!(f, "{argument}: expected {expected} elements, got {actual}"),
            Self::Backend { backend, message } => write!(f, "{backend:?}: {message}"),
        }
    }
}
impl std::error::Error for Error {}
pub type Result<T> = std::result::Result<T, Error>;

// Conservative facade bounds. The backends enforce their own, possibly
// tighter, limits (including the certificate graph and V3 wire limits).
const ELEMENT_LIMIT: usize = 1_000_000;
const NODE_LIMIT: usize = 100_000;

fn width(shape: Shape) -> Result<usize> {
    match shape {
        Shape::Scalar => Ok(1),
        Shape::Vector(n) if (1..=ELEMENT_LIMIT).contains(&n) => Ok(n),
        _ => Err(Error::Shape("vector width must be in 1..=1000000")),
    }
}
fn finite(xs: &[f64], name: &'static str) -> Result<()> {
    if xs.iter().all(|x| x.is_finite()) {
        Ok(())
    } else {
        Err(Error::NonFinite(name))
    }
}
fn length(xs: &[f64], expected: usize, argument: &'static str) -> Result<()> {
    if xs.len() == expected {
        Ok(())
    } else {
        Err(Error::Length {
            argument,
            expected,
            actual: xs.len(),
        })
    }
}
