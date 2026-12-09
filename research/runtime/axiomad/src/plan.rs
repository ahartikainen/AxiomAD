//! Lowering and dispatch adapters for the existing native evaluators.
use crate::graph::{Graph, Op};
use crate::{
    finite, length, width, Backend, CompileOptions, Error, ExecutionPolicy, Method, Operation,
    Result, Shape,
};
use axiomad_v2::{structured as v3, v4_bulk as v4, v4_special::SpecialFunction as Special};
use std::fmt::Write as _;

/// Coordinates are flattened in runtime input declaration order. The active
/// offset, when present, indexes the compact direction and derivative arrays.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InputLayout {
    pub shape: Shape,
    pub offset: usize,
    pub active_offset: Option<usize>,
}

/// Immutable, shareable execution plan. The selected backend never changes.
pub struct Plan {
    options: CompileOptions,
    inputs: Vec<InputLayout>,
    input_len: usize,
    active_indices: Vec<usize>,
    output_shape: Shape,
    inner: Compiled,
}
enum Compiled {
    Structured {
        plan: Box<v3::Prepared>,
        constants: Vec<f64>,
    },
    Bulk(Box<v4::Plan>),
    Certified(Box<v4::CertifiedPlan>),
}
impl std::fmt::Debug for Plan {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Plan")
            .field("options", &self.options)
            .field("inputs", &self.inputs)
            .field("output_shape", &self.output_shape)
            .finish_non_exhaustive()
    }
}
fn backend_error(backend: Backend, message: impl Into<String>) -> Error {
    Error::Backend {
        backend,
        message: message.into(),
    }
}
fn v3_error(message: String) -> Error {
    backend_error(Backend::StructuredV3, message)
}
fn v4_error(message: &'static str) -> Error {
    backend_error(Backend::BulkV4, message)
}
fn unsupported(operation: Operation, options: CompileOptions) -> Error {
    Error::UnsupportedOperation {
        operation,
        backend: options.backend,
        policy: options.policy,
    }
}

impl Plan {
    pub(crate) fn compile(graph: &Graph, output: usize, options: CompileOptions) -> Result<Self> {
        if !options.supported() {
            return Err(Error::UnsupportedPolicy {
                backend: options.backend,
                policy: options.policy,
            });
        }
        let output_shape = graph.nodes[output].shape;
        if options.policy == ExecutionPolicy::Certified && output_shape != Shape::Scalar {
            return Err(Error::Shape("certified execution requires a scalar output"));
        }
        let mut inputs = Vec::new();
        let mut input_len = 0;
        let mut active_indices = Vec::new();
        // Validate ALL nodes, including dead branches. No implicit elimination,
        // reassociation, execution-policy fallback, or backend substitution.
        for node in &graph.nodes {
            let op = node.op.code();
            if !op.supported(options)
                || (options.backend == Backend::BulkV4
                    && op.info().bulk_scalar_operand
                    && node.shape != Shape::Scalar)
            {
                return Err(unsupported(op, options));
            }
            if let Op::Input(active) = node.op {
                let n = width(node.shape)?;
                inputs.push(InputLayout {
                    shape: node.shape,
                    offset: input_len,
                    active_offset: active.then_some(active_indices.len()),
                });
                if active {
                    active_indices.extend(input_len..input_len + n);
                }
                input_len += n;
            }
        }
        let inner = match options.backend {
            Backend::StructuredV3 => lower_v3(graph, output)?,
            Backend::BulkV4 => lower_v4(graph, output, options)?,
        };
        Ok(Self {
            options,
            inputs,
            input_len,
            active_indices,
            output_shape,
            inner,
        })
    }
    pub fn options(&self) -> CompileOptions {
        self.options
    }
    pub fn inputs(&self) -> &[InputLayout] {
        &self.inputs
    }
    pub fn input_len(&self) -> usize {
        self.input_len
    }
    pub fn active_len(&self) -> usize {
        self.active_indices.len()
    }
    pub fn output_shape(&self) -> Shape {
        self.output_shape
    }
    pub fn output_len(&self) -> usize {
        match self.output_shape {
            Shape::Scalar => 1,
            Shape::Vector(n) => n,
        }
    }
    /// A width-one vector is still a vector, not a scalar objective.
    pub fn supports(&self, method: Method) -> bool {
        use Method::*;
        match &self.inner {
            Compiled::Structured { .. } | Compiled::Bulk(_) => match method {
                Value | Jvp | Vjp | Jacobian => true,
                Gradient | Hvp | Hessian => self.output_shape == Shape::Scalar,
                _ => false,
            },
            Compiled::Certified(_) => matches!(method, CertifiedGradient | CertifiedHvp),
        }
    }
    pub fn workspace(&self) -> Result<Workspace<'_>> {
        let engine = match &self.inner {
            Compiled::Structured { plan, constants } => {
                let mut flat = vec![0.; self.input_len];
                flat.extend_from_slice(constants);
                let dirs = vec![0.; flat.len()];
                let zero_seed = vec![0.; self.output_len()];
                Engine::Structured(Box::new(StructuredWorkspace {
                    plan,
                    ws: v3::Workspace::default(),
                    primal: v3::GradientWorkspace::default(),
                    flat,
                    dirs,
                    zero_seed,
                }))
            }
            Compiled::Bulk(plan) => match self.options.policy {
                ExecutionPolicy::Fast => Engine::Fast(Box::new(FastWorkspace {
                    plan,
                    gradient: None,
                    mixed: None,
                })),
                ExecutionPolicy::Checked => {
                    Engine::Checked(Box::new(plan.checked_workspace().map_err(v4_error)?))
                }
                ExecutionPolicy::IntegerChecked => Engine::IntegerChecked(Box::new(
                    plan.integer_checked_workspace().map_err(v4_error)?,
                )),
                ExecutionPolicy::Certified => return Err(Error::VerifierRequired),
            },
            Compiled::Certified(_) => return Err(Error::VerifierRequired),
        };
        Ok(Workspace { plan: self, engine })
    }
    /// Keep exact words and rational radii in the original certified result
    /// types. No uncertified convenience path is available on a certified plan.
    pub fn certified_workspace<'a>(
        &'a self,
        verifier: &'a v4::LeanVerifier,
    ) -> Result<v4::CertifiedWorkspace<'a>> {
        match &self.inner {
            Compiled::Certified(plan) => plan.workspace(verifier).map_err(v4_error),
            _ => Err(Error::UnsupportedMethod(Method::CertifiedHvp)),
        }
    }
    pub(crate) fn validate(&self, method: Method, inputs: &[f64]) -> Result<()> {
        if !self.supports(method) {
            return Err(Error::UnsupportedMethod(method));
        }
        length(inputs, self.input_len, "inputs")?;
        finite(inputs, "inputs")
    }
    fn direction(&self, direction: &[f64]) -> Result<()> {
        length(direction, self.active_len(), "direction")?;
        finite(direction, "direction")
    }
    fn project(&self, all: &[f64]) -> Vec<f64> {
        self.active_indices.iter().map(|&i| all[i]).collect()
    }
}

/// Legacy V3 uses newest-first wire references. Keep wire positions distinct
/// from graph IDs and from actual evaluator registers (copies can alias).
struct Wire {
    registers: usize,
    instructions: usize,
    body: String,
    data: Vec<f64>,
}
impl Wire {
    fn reference(&self, position: usize) -> usize {
        self.registers - 1 - position
    }
    fn emit(&mut self, row: String) -> Result<usize> {
        // V3 allows at most 100002 lines including its header and output.
        if self.instructions >= 99_999 {
            return Err(Error::ResourceLimit("V3 wire instructions"));
        }
        let position = self.registers;
        self.registers += 1;
        self.instructions += 1;
        self.body.push_str(&row);
        self.body.push('\n');
        Ok(position)
    }
    fn unary(&mut self, x: usize, name: &str) -> Result<usize> {
        self.emit(format!("unary {} {name}", self.reference(x)))
    }
    fn binary(&mut self, a: usize, b: usize, name: &str) -> Result<usize> {
        self.emit(format!(
            "{name} {} {}",
            self.reference(a),
            self.reference(b)
        ))
    }
    fn broadcast(&mut self, a: usize, n: usize) -> Result<usize> {
        self.emit(format!("broadcast {} {n}", self.reference(a)))
    }
}
fn lower_v3(graph: &Graph, output: usize) -> Result<Compiled> {
    let mut map = vec![0; graph.nodes.len()];
    let mut widths = Vec::new();
    let mut constants = Vec::new();
    // Runtime inputs occupy the first lane range; immutable literal groups
    // follow as private inputs with zero tangents. No caller can replace them.
    for (i, node) in graph.nodes.iter().enumerate() {
        if matches!(node.op, Op::Input(_)) {
            map[i] = widths.len();
            widths.push(width(node.shape)?);
        }
    }
    for (i, node) in graph.nodes.iter().enumerate() {
        if let Op::Constant(values) = &node.op {
            map[i] = widths.len();
            widths.push(values.len());
            constants.extend_from_slice(values);
        }
    }
    let prefix = widths.len();
    for (i, node) in graph.nodes.iter().enumerate() {
        if matches!(node.op, Op::Input(_) | Op::Constant(_)) {
            map[i] = prefix - 1 - map[i];
        }
    }
    let mut w = Wire {
        registers: prefix,
        instructions: 0,
        body: String::new(),
        data: Vec::new(),
    };
    for (i, node) in graph.nodes.iter().enumerate() {
        use Operation::*;
        map[i] = match &node.op {
            Op::Input(_) | Op::Constant(_) => continue,
            Op::Unary(op, a) => {
                let x = map[*a];
                let name = match op {
                    Neg => "neg",
                    Square => "square",
                    Reciprocal => "inv",
                    Exp => "exp",
                    Log => "log",
                    Sigmoid => "sigmoid",
                    Softplus => "softplus",
                    Sum => {
                        map[i] = w.emit(format!("sum {}", w.reference(x)))?;
                        continue;
                    }
                    _ => return Err(unsupported(*op, CompileOptions::default())),
                };
                w.unary(x, name)?
            }
            Op::Binary(op, a, b) => {
                let (a, b) = (map[*a], map[*b]);
                match op {
                    Add => w.binary(a, b, "add")?,
                    Sub => {
                        let neg = w.unary(b, "neg")?;
                        w.binary(a, neg, "add")?
                    }
                    Mul => w.binary(a, b, "mul")?,
                    Scale => {
                        let a = match node.shape {
                            Shape::Scalar => a,
                            Shape::Vector(n) => w.broadcast(a, n)?,
                        };
                        w.binary(a, b, "mul")?
                    }
                    _ => return Err(unsupported(*op, CompileOptions::default())),
                }
            }
            Op::Broadcast(a) => w.broadcast(map[*a], width(node.shape)?)?,
            Op::Gather(a, indices) => {
                let mut row = format!("gather {}", w.reference(map[*a]));
                for j in indices {
                    write!(row, " {j}").unwrap();
                }
                w.emit(row)?
            }
            Op::Scatter(a, indices) => {
                let mut row = format!("scatter {} {}", w.reference(map[*a]), width(node.shape)?);
                for j in indices {
                    write!(row, " {j}").unwrap();
                }
                w.emit(row)?
            }
            Op::MatVec(a, matrix) => {
                let mut row = format!(
                    "mat {} {} {}",
                    w.reference(map[*a]),
                    width(node.shape)?,
                    width(graph.nodes[*a].shape)?
                );
                let start = w.data.len();
                w.data.extend_from_slice(matrix);
                for j in start..w.data.len() {
                    write!(row, " d:{j}").unwrap();
                }
                w.emit(row)?
            }
        };
    }
    let mut text = format!("AXIOMAD 3\ninputs {} 0", w.data.len());
    for n in widths {
        write!(text, " {n}").unwrap();
    }
    text.push('\n');
    text.push_str(&w.body);
    write!(text, "output {}", w.reference(map[output])).unwrap();
    let plan = v3::Prepared::prepare(&text, &w.data, v3::Policy::Ordered).map_err(v3_error)?;
    Ok(Compiled::Structured {
        plan: Box::new(plan),
        constants,
    })
}

fn lower_v4(graph: &Graph, output: usize, options: CompileOptions) -> Result<Compiled> {
    let mut map = vec![0; graph.nodes.len()];
    let mut inputs = Vec::new();
    for (i, node) in graph.nodes.iter().enumerate() {
        if let Op::Input(active) = node.op {
            map[i] = inputs.len();
            inputs.push(v4::Input {
                shape: node.shape,
                active,
            });
        }
    }
    let mut ops = Vec::new();
    for (i, node) in graph.nodes.iter().enumerate() {
        use Operation::*;
        let op = match &node.op {
            Op::Input(_) => continue,
            Op::Constant(values) => v4::Op::Constant(node.shape, values),
            Op::Unary(op, a) => {
                let a = map[*a];
                match op {
                    Sum => v4::Op::Sum(a),
                    Softmax => v4::Op::Softmax(a),
                    _ => v4::Op::Special {
                        input: a,
                        function: match op {
                            Neg => Special::Neg,
                            Square => Special::Square,
                            Reciprocal => Special::Reciprocal,
                            Sqrt => Special::Sqrt,
                            DividePacked => Special::Divide,
                            FmaPacked => Special::Fma,
                            LogSumExp => Special::LogSumExp,
                            _ => return Err(unsupported(*op, options)),
                        },
                    },
                }
            }
            Op::Binary(op, a, b) => {
                let (a, b) = (map[*a], map[*b]);
                match op {
                    Add => v4::Op::Add(a, b),
                    Sub => v4::Op::Sub(a, b),
                    Mul => v4::Op::Mul(a, b),
                    Scale => v4::Op::Scale(a, b),
                    _ => return Err(unsupported(*op, options)),
                }
            }
            Op::MatVec(a, matrix) => v4::Op::MatVec {
                input: map[*a],
                rows: width(node.shape)?,
                matrix,
            },
            _ => return Err(unsupported(node.op.code(), options)),
        };
        map[i] = inputs.len() + ops.len();
        ops.push(op);
    }
    if options.policy == ExecutionPolicy::Certified {
        let plan = v4::CertifiedPlan::prepare(&inputs, &ops, map[output], options.reuse_arena)
            .map_err(v4_error)?;
        Ok(Compiled::Certified(Box::new(plan)))
    } else {
        let plan = v4::Plan::prepare_general(&inputs, &ops, map[output], options.reuse_arena)
            .map_err(v4_error)?;
        Ok(Compiled::Bulk(Box::new(plan)))
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct ValueGradient {
    pub value: f64,
    pub gradient: Vec<f64>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct ValueJvp {
    pub value: Vec<f64>,
    pub tangent: Vec<f64>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct ValueVjp {
    pub value: Vec<f64>,
    pub gradient: Vec<f64>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct Hvp {
    pub value: f64,
    pub gradient: Vec<f64>,
    pub product: Vec<f64>,
}

/// Reusable engine buffers for one caller. Results are owned copies, so they
/// survive subsequent evaluations and failed calls. No allocation-free public
/// API guarantee is made by this first facade.
pub struct Workspace<'a> {
    plan: &'a Plan,
    engine: Engine<'a>,
}
enum Engine<'a> {
    Structured(Box<StructuredWorkspace<'a>>),
    Fast(Box<FastWorkspace<'a>>),
    Checked(Box<v4::CheckedWorkspace<'a>>),
    IntegerChecked(Box<v4::CheckedWorkspace<'a, true>>),
}
struct FastWorkspace<'a> {
    plan: &'a v4::Plan,
    // Allocate each native arena only on the first request that needs it.
    gradient: Option<v4::Workspace<'a>>,
    mixed: Option<v4::MixedWorkspace<'a>>,
}
struct StructuredWorkspace<'a> {
    plan: &'a v3::Prepared,
    ws: v3::Workspace,
    primal: v3::GradientWorkspace,
    flat: Vec<f64>,
    dirs: Vec<f64>,
    zero_seed: Vec<f64>,
}
impl StructuredWorkspace<'_> {
    fn bind(&mut self, inputs: &[f64], indices: &[usize], direction: Option<&[f64]>) {
        self.flat[..inputs.len()].copy_from_slice(inputs);
        self.dirs.fill(0.);
        if let Some(d) = direction {
            for (&i, &v) in indices.iter().zip(d) {
                self.dirs[i] = v;
            }
        }
    }
    fn value(&mut self) -> Result<Vec<f64>> {
        Ok(self
            .plan
            .value_with_workspace(&mut self.primal, &[], &self.flat)
            .map_err(v3_error)?
            .to_vec())
    }
    fn forward(&mut self) -> Result<ValueJvp> {
        let (value, tangent) = self
            .plan
            .value_and_jvp_with_workspace(&mut self.ws, &[], &self.flat, &[], &self.dirs)
            .map_err(v3_error)?;
        Ok(ValueJvp {
            value: value.to_vec(),
            tangent: tangent.to_vec(),
        })
    }
    fn reverse(&mut self, seed: &[f64]) -> Result<&axiomad_v2::Output> {
        self.plan
            .run_with_workspace(
                &mut self.ws,
                v3::Kernel::Auto,
                &[],
                &self.flat,
                &[],
                seed,
                &self.dirs,
                &self.zero_seed,
            )
            .map_err(v3_error)
    }
}
impl Workspace<'_> {
    pub fn plan(&self) -> &Plan {
        self.plan
    }
    /// Forward-only value API. No reverse traversal; ordinary arithmetic
    /// special nodes use value-only primitives. Checked lane arithmetic
    /// operates on value words; other special kernels may still require
    /// their conservative local derivative-domain checks.
    pub fn value(&mut self, inputs: &[f64]) -> Result<Vec<f64>> {
        self.plan.validate(Method::Value, inputs)?;
        match &mut self.engine {
            Engine::Structured(s) => {
                s.flat[..inputs.len()].copy_from_slice(inputs);
                s.value()
            }
            Engine::Fast(s) => Ok(s
                .gradient
                .get_or_insert_with(|| s.plan.workspace())
                .value(inputs)
                .map_err(v4_error)?
                .to_vec()),
            Engine::Checked(s) => Ok(s.value(inputs).map_err(v4_error)?.to_vec()),
            Engine::IntegerChecked(s) => Ok(s.value(inputs).map_err(v4_error)?.to_vec()),
        }
    }
    pub fn value_and_grad(&mut self, inputs: &[f64]) -> Result<ValueGradient> {
        self.plan.validate(Method::Gradient, inputs)?;
        let (value, gradient) = match &mut self.engine {
            Engine::Structured(s) => {
                s.bind(inputs, &self.plan.active_indices, None);
                let r = s.reverse(&[1.])?;
                (r.value[0], self.plan.project(&r.input_gradient))
            }
            Engine::Fast(s) => {
                let (v, g) = s
                    .gradient
                    .get_or_insert_with(|| s.plan.workspace())
                    .gradient(inputs)
                    .map_err(v4_error)?;
                (v, g.to_vec())
            }
            Engine::Checked(s) => {
                let (v, g) = s.gradient(inputs).map_err(v4_error)?;
                (v, g.to_vec())
            }
            Engine::IntegerChecked(s) => {
                let (v, g) = s.gradient(inputs).map_err(v4_error)?;
                (v, g.to_vec())
            }
        };
        Ok(ValueGradient { value, gradient })
    }
    pub fn grad(&mut self, inputs: &[f64]) -> Result<Vec<f64>> {
        Ok(self.value_and_grad(inputs)?.gradient)
    }
    /// JVP in compact active input order. Inactive and constant lanes have zero direction.
    pub fn jvp(&mut self, inputs: &[f64], direction: &[f64]) -> Result<ValueJvp> {
        self.plan.validate(Method::Jvp, inputs)?;
        self.plan.direction(direction)?;
        match &mut self.engine {
            Engine::Structured(s) => {
                s.bind(inputs, &self.plan.active_indices, Some(direction));
                s.forward()
            }
            Engine::Fast(s) => {
                let (v, d) = s
                    .mixed
                    .get_or_insert_with(|| s.plan.mixed_workspace())
                    .jvp(inputs, direction)
                    .map_err(v4_error)?;
                Ok(ValueJvp {
                    value: v.to_vec(),
                    tangent: d.to_vec(),
                })
            }
            Engine::Checked(s) => {
                let (v, d) = s.jvp(inputs, direction).map_err(v4_error)?;
                Ok(ValueJvp {
                    value: v.to_vec(),
                    tangent: d.to_vec(),
                })
            }
            Engine::IntegerChecked(s) => {
                let (v, d) = s.jvp(inputs, direction).map_err(v4_error)?;
                Ok(ValueJvp {
                    value: v.to_vec(),
                    tangent: d.to_vec(),
                })
            }
        }
    }
    /// Arbitrary output cotangent, including vector outputs. Returns J^T seed.
    pub fn vjp(&mut self, inputs: &[f64], seed: &[f64]) -> Result<ValueVjp> {
        self.plan.validate(Method::Vjp, inputs)?;
        length(seed, self.plan.output_len(), "seed")?;
        finite(seed, "seed")?;
        match &mut self.engine {
            Engine::Structured(s) => {
                s.bind(inputs, &self.plan.active_indices, None);
                let r = s.reverse(seed)?;
                Ok(ValueVjp {
                    value: r.value.clone(),
                    gradient: self.plan.project(&r.input_gradient),
                })
            }
            Engine::Fast(s) => {
                let (v, g) = s
                    .gradient
                    .get_or_insert_with(|| s.plan.workspace())
                    .vjp(inputs, seed)
                    .map_err(v4_error)?;
                Ok(ValueVjp {
                    value: v.to_vec(),
                    gradient: g.to_vec(),
                })
            }
            Engine::Checked(s) => {
                let (v, g) = s.vjp(inputs, seed).map_err(v4_error)?;
                Ok(ValueVjp {
                    value: v.to_vec(),
                    gradient: g.to_vec(),
                })
            }
            Engine::IntegerChecked(s) => {
                let (v, g) = s.vjp(inputs, seed).map_err(v4_error)?;
                Ok(ValueVjp {
                    value: v.to_vec(),
                    gradient: g.to_vec(),
                })
            }
        }
    }
    /// Hessian-vector product of a scalar objective, in compact active order.
    pub fn hvp(&mut self, inputs: &[f64], direction: &[f64]) -> Result<Hvp> {
        self.plan.validate(Method::Hvp, inputs)?;
        self.plan.direction(direction)?;
        let (value, gradient, product) = match &mut self.engine {
            Engine::Structured(s) => {
                s.bind(inputs, &self.plan.active_indices, Some(direction));
                let r = s.reverse(&[1.])?;
                (
                    r.value[0],
                    self.plan.project(&r.input_gradient),
                    self.plan.project(&r.input_hvp),
                )
            }
            Engine::Fast(s) => {
                let (v, g, h) = s
                    .mixed
                    .get_or_insert_with(|| s.plan.mixed_workspace())
                    .hvp(inputs, direction)
                    .map_err(v4_error)?;
                (v, g.to_vec(), h.to_vec())
            }
            Engine::Checked(s) => {
                let (v, g, h) = s.hvp(inputs, direction).map_err(v4_error)?;
                (v, g.to_vec(), h.to_vec())
            }
            Engine::IntegerChecked(s) => {
                let (v, g, h) = s.hvp(inputs, direction).map_err(v4_error)?;
                (v, g.to_vec(), h.to_vec())
            }
        };
        Ok(Hvp {
            value,
            gradient,
            product,
        })
    }
}
