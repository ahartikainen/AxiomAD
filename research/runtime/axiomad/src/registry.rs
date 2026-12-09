//! One operation inventory for graph admission, capability queries and docs.

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Backend {
    /// Existing ordered V3 shaped executor with arbitrary output cotangents.
    #[default]
    StructuredV3,
    /// Existing V4 shaped arena executor with scalar or vector output.
    BulkV4,
}
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum ExecutionPolicy {
    /// Ordinary native evaluation; no global formal error guarantee.
    #[default]
    Fast,
    /// V4's existing checked arithmetic candidate path.
    Checked,
    /// V4's checked integer candidate path; not a whole-graph certificate.
    IntegerChecked,
    /// Existing external Lean certificate path; requires an explicit verifier.
    Certified,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CompileOptions {
    pub backend: Backend,
    pub policy: ExecutionPolicy,
    /// V4 only. V3 uses its existing workspace schedule.
    pub reuse_arena: bool,
}
impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            backend: Backend::StructuredV3,
            policy: ExecutionPolicy::Fast,
            reuse_arena: true,
        }
    }
}
impl CompileOptions {
    pub const fn bulk(policy: ExecutionPolicy) -> Self {
        Self {
            backend: Backend::BulkV4,
            policy,
            reuse_arena: true,
        }
    }
    pub const fn supported(self) -> bool {
        matches!(self.backend, Backend::BulkV4) || matches!(self.policy, ExecutionPolicy::Fast)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Method {
    Value,
    Gradient,
    Jvp,
    Vjp,
    Hvp,
    Jacobian,
    Hessian,
    CertifiedGradient,
    CertifiedHvp,
}

/// Capability flags apply to the stated shape restrictions. The facade and
/// adapters do not inherit L4 solely because a lower-level kernel has a proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OperationInfo {
    pub name: &'static str,
    pub structured_v3: bool,
    pub bulk_v4: bool,
    pub checked_v4: bool,
    pub bulk_scalar_operand: bool,
    pub shape_rule: &'static str,
    pub facade_formal_status: &'static str,
}

macro_rules! registry {
    ($($variant:ident => ($name:literal, $v3:literal, $v4:literal, $checked:literal, $scalar:literal, $shape:literal)),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub enum Operation { $($variant),+ }
        impl Operation {
            pub const ALL: &'static [Self] = &[$(Self::$variant),+];
            pub const fn info(self) -> OperationInfo {
                match self { $(Self::$variant => OperationInfo {
                    name: $name, structured_v3: $v3, bulk_v4: $v4, checked_v4: $checked,
                    bulk_scalar_operand: $scalar, shape_rule: $shape,
                    facade_formal_status: "unassessed",
                }),+ }
            }
        }
    }
}
registry! {
    Input => ("input", true, true, true, false, "scalar or vector"),
    Constant => ("constant", true, true, true, false, "finite scalar or vector"),
    Add => ("add", true, true, true, false, "equal shapes"),
    Sub => ("sub", true, true, true, false, "equal shapes"),
    Mul => ("mul", true, true, true, false, "equal shapes"),
    Scale => ("scale", true, true, true, false, "scalar times scalar or vector"),
    Neg => ("neg", true, true, true, true, "elementwise in V3; scalar in V4"),
    Square => ("square", true, true, true, true, "elementwise in V3; scalar in V4"),
    Reciprocal => ("reciprocal", true, true, true, true, "elementwise in V3; scalar in V4"),
    Sqrt => ("sqrt", false, true, true, true, "nonnegative scalar value; positive derivative domain"),
    Exp => ("exp", true, false, false, false, "elementwise"),
    Log => ("log", true, false, false, false, "elementwise positive input"),
    Sigmoid => ("sigmoid", true, false, false, false, "elementwise"),
    Softplus => ("softplus", true, false, false, false, "elementwise"),
    DividePacked => ("divide_packed", false, true, true, false, "vector of length 2 to scalar"),
    FmaPacked => ("fma_packed", false, true, true, false, "vector of length 3 to scalar"),
    Sum => ("sum", true, true, true, false, "scalar or vector to scalar"),
    Softmax => ("softmax", false, true, false, false, "nonempty vector"),
    LogSumExp => ("log_sum_exp", false, true, false, false, "nonempty vector to scalar"),
    Broadcast => ("broadcast", true, false, false, false, "scalar to vector"),
    Gather => ("gather", true, false, false, false, "indexed vector"),
    Scatter => ("scatter", true, false, false, false, "indexed additive vector"),
    MatVec => ("matvec", true, true, false, false, "fixed row-major matrix and vector"),
}
impl Operation {
    /// Operation-level availability, not a promise of graph admission or of
    /// successful evaluation. Backend shape/domain/resource limits still apply.
    pub const fn supported(self, options: CompileOptions) -> bool {
        let info = self.info();
        match (options.backend, options.policy) {
            (Backend::StructuredV3, ExecutionPolicy::Fast) => info.structured_v3,
            (Backend::BulkV4, ExecutionPolicy::Fast) => info.bulk_v4,
            (Backend::BulkV4, _) => info.checked_v4,
            _ => false,
        }
    }
}
