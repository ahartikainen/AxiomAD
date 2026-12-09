//! Opt-in certificate-backed shaped arithmetic workspace. Every arithmetic
//! candidate is checked, and unsupported operations are rejected at creation.
//! This path deliberately uses the scalar lane schedule, never SIMD/libm
//! fallbacks. Full planner/executor correspondence is a separate proof goal.
use super::{AdmittedBackend, Evaluation, Jet, Kind, Plan, Result, SpecialFunction};
use crate::checked_scalar::{checked_literal, checked_value, CheckedWord};
use crate::native_guards::{
    jet_add, jet_div, jet_mul, jet_neg, jet_sub, positive_finite_word, scalar_local_direction,
    scalar_local_parts,
};
use std::ops::{Add, AddAssign, Div, Mul, Neg, Sub};

#[derive(Clone, Copy)]
struct CheckedDual<const INTEGER: bool> {
    v: CheckedWord<INTEGER>,
    d: CheckedWord<INTEGER>,
}
impl<const INTEGER: bool> CheckedDual<INTEGER> {
    fn new(v: CheckedWord<INTEGER>, d: CheckedWord<INTEGER>) -> Self {
        Self { v, d }
    }
    fn poison() -> Self {
        Self::input(f64::NAN, f64::NAN)
    }
}
impl<const INTEGER: bool> crate::native_guards::ScalarArithmetic for CheckedDual<INTEGER> {
    fn plus(self, b: Self) -> Self {
        self + b
    }
    fn minus(self, b: Self) -> Self {
        self - b
    }
    fn times(self, b: Self) -> Self {
        self * b
    }
    fn quotient(self, b: Self) -> Self {
        self / b
    }
    fn opposite(self) -> Self {
        -self
    }
}
impl<const INTEGER: bool> Add for CheckedDual<INTEGER> {
    type Output = Self;
    fn add(self, b: Self) -> Self {
        let (v, d) = jet_add((self.v, self.d), (b.v, b.d));
        Self::new(v, d)
    }
}
impl<const INTEGER: bool> Sub for CheckedDual<INTEGER> {
    type Output = Self;
    fn sub(self, b: Self) -> Self {
        let (v, d) = jet_sub((self.v, self.d), (b.v, b.d));
        Self::new(v, d)
    }
}
impl<const INTEGER: bool> Mul for CheckedDual<INTEGER> {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        let (v, d) = jet_mul((self.v, self.d), (b.v, b.d));
        Self::new(v, d)
    }
}
impl<const INTEGER: bool> Div for CheckedDual<INTEGER> {
    type Output = Self;
    fn div(self, b: Self) -> Self {
        let (v, d) = jet_div((self.v, self.d), (b.v, b.d));
        Self::new(v, d)
    }
}
impl<const INTEGER: bool> Neg for CheckedDual<INTEGER> {
    type Output = Self;
    fn neg(self) -> Self {
        let (v, d) = jet_neg((self.v, self.d));
        Self::new(v, d)
    }
}
impl<const INTEGER: bool> AddAssign for CheckedDual<INTEGER> {
    fn add_assign(&mut self, b: Self) {
        *self = *self + b;
    }
}
fn special_tag(f: SpecialFunction) -> Option<(u8, usize)> {
    Some(match f {
        SpecialFunction::Neg => (0, 1),
        SpecialFunction::Square => (1, 1),
        SpecialFunction::Reciprocal => (2, 1),
        SpecialFunction::Divide => (6, 2),
        SpecialFunction::Sqrt => (7, 1),
        SpecialFunction::Fma => (8, 3),
        _ => return None,
    })
}
fn checked_special<const INTEGER: bool>(
    function: SpecialFunction,
    x: &[CheckedDual<INTEGER>],
    score: Option<&mut [CheckedDual<INTEGER>]>,
) -> Result<CheckedDual<INTEGER>> {
    let (tag, width) = special_tag(function).ok_or("unsupported certified arithmetic operation")?;
    if x.len() != width || x.iter().any(|v| !v.finite()) {
        return Err("invalid certified arithmetic operands");
    }
    // Exact local negation is shared by both checked scalar-lane workspaces.
    // Do not call a floating-point candidate provider for this node.
    if tag == 0 {
        let (v, d, g, h) = crate::v4_arithmetic::negation_node_words(x[0].v.word, x[0].d.word)
            .ok_or("invalid negation words")?;
        let word = |w| {
            crate::native_guards::certified_literal(
                crate::checked_scalar::WorkspaceCandidate::<INTEGER>,
                w,
            )
        };
        if let Some(gout) = score {
            if gout.len() != 1 {
                return Err("invalid certified score width");
            }
            gout[0] = CheckedDual::new(word(g), word(h));
        }
        return Ok(CheckedDual::new(word(v), word(d)));
    }
    if tag == 7 && !x[0].v.word.is_some_and(positive_finite_word) {
        return Err("sqrt jet requires positive finite input");
    }
    let z = checked_literal(0.);
    let mut vals = [z; 3];
    let mut ds = [z; 3];
    for (i, v) in x.iter().enumerate() {
        vals[i] = v.v;
        ds[i] = v.d;
    }
    let local = scalar_local_parts(
        tag,
        vals[0],
        vals[1],
        vals[2],
        z,
        checked_literal(1.),
        checked_literal(2.),
    )
    .ok_or("invalid certified arithmetic opcode")?;
    let (tangent, (d0, d1, d2)) =
        scalar_local_direction(&local, (ds[0], ds[1], ds[2]), z, width as u8)
            .ok_or("invalid certified arithmetic arity")?;
    let (g0, g1, g2) = local.gradient;
    let (h00, h01, h02, h11, h12, h22) = local.hessian;
    // Validate all coefficients even if the operation is inactive. This
    // retains the existing scalar-jet finite-domain behavior.
    if [
        local.value,
        g0,
        g1,
        g2,
        h00,
        h01,
        h02,
        h11,
        h12,
        h22,
        tangent,
        d0,
        d1,
        d2,
    ]
    .iter()
    .any(|v| v.word.is_none())
    {
        return Err("uncertified scalar derivative");
    }
    if let Some(g) = score {
        if g.len() != width {
            return Err("invalid certified score width");
        }
        let gs = [g0, g1, g2];
        let hs = [d0, d1, d2];
        for (i, o) in g.iter_mut().enumerate() {
            *o = CheckedDual::new(gs[i], hs[i]);
        }
    }
    Ok(CheckedDual::new(local.value, tangent))
}
impl<const INTEGER: bool> Jet for CheckedDual<INTEGER> {
    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    const DIRECTIONAL: bool = true;
    fn c(v: f64) -> Self {
        Self::input(v, 0.)
    }
    fn input(v: f64, d: f64) -> Self {
        Self::new(checked_literal(v), checked_literal(d))
    }
    fn value(self) -> f64 {
        checked_value(self.v)
    }
    fn tangent(self) -> f64 {
        checked_value(self.d)
    }
    fn finite(self) -> bool {
        self.v.word.is_some() && self.d.word.is_some()
    }
    // Unsupported functions fail closed if an accidental future dispatch
    // bypasses the workspace whitelist.
    fn exp(self) -> Self {
        Self::poison()
    }
    fn bernoulli(self, _y: f64) -> (Self, Self) {
        (Self::poison(), Self::poison())
    }
    fn grouped_bernoulli(self, _n: f64, _k: f64) -> (Self, Self) {
        (Self::poison(), Self::poison())
    }
    fn certified_negation_pull(out: &mut [Self], w: &[Self]) -> Option<Result<()>> {
        if !INTEGER {
            return None;
        }
        if out.len() != 1 || w.len() != 1 {
            return Some(Err("invalid negation reverse width"));
        }
        match crate::v4_arithmetic::negation_pull_words(
            out[0].v.word,
            out[0].d.word,
            w[0].v.word,
            w[0].d.word,
        ) {
            Some((v, d)) => {
                let word = |w| {
                    crate::native_guards::certified_literal(
                        crate::checked_scalar::WorkspaceCandidate::<INTEGER>,
                        w,
                    )
                };
                out[0] = Self::new(word(v), word(d));
                Some(Ok(()))
            }
            None => Some(Err("uncertified negation pullback")),
        }
    }
    fn primal_plus(self, b: Self) -> Self {
        let v = crate::native_guards::ScalarArithmetic::plus(self.v, b.v);
        Self::new(v, checked_literal(0.))
    }
    fn forward_lanes<const OP: u8>(
        backend: AdmittedBackend, out: &mut [Self], a: &[Self], b: &[Self], w: Self,
        primal_only: bool,
    ) {
        if !primal_only {
            Self::lanes::<OP>(backend, out, a, b, w);
            return;
        }
        let zero = checked_literal(0.);
        for ((o, x), y) in out.iter_mut().zip(a).zip(b) {
            let v = crate::native_guards::lane_value(OP, o.v, x.v, y.v, w.v)
                .expect("invalid scalar lane opcode");
            *o = Self::new(v, zero);
        }
    }
    fn primal_special(function: SpecialFunction, x: &[Self]) -> Option<Result<Self>> {
        let (tag, width) = special_tag(function)?;
        if x.len() != width || x.iter().any(|v| !v.finite()) {
            return Some(Err("invalid certified arithmetic operands"));
        }
        let v = crate::native_guards::certified_step(
            crate::checked_scalar::WorkspaceCandidate::<INTEGER>, tag,
            x[0].v.word, x.get(1).map_or(Some(0), |x| x.v.word),
            x.get(2).map_or(Some(0), |x| x.v.word),
        );
        Some(if v.word.is_some() {
            Ok(Self::new(v, checked_literal(0.)))
        } else {
            Err("uncertified primal arithmetic")
        })
    }
    fn certified_special(
        function: SpecialFunction,
        x: &[Self],
        score: Option<&mut [Self]>,
    ) -> Option<Result<Self>> {
        Some(checked_special(function, x, score))
    }
}

/// Reusable scalar-lane workspace for certificate-backed arithmetic and its
/// gradients/HVPs. It rejects unsupported or uncertifiable computations.
/// No claim is made for default hardware or SIMD execution.
pub struct CheckedWorkspace<'a, const INTEGER: bool = false> {
    engine: Evaluation<'a, CheckedDual<INTEGER>>,
    gradient: Vec<f64>,
    product: Vec<f64>,
    values: Vec<f64>,
    tangents: Vec<f64>,
    exact_words: Vec<u64>,
    exact_directions: Vec<u64>,
}
impl Plan {
    pub fn checked_workspace(&self) -> Result<CheckedWorkspace<'_>> {
        self.checked_workspace_with::<false>()
    }
    /// Use the integer-only candidate generator inside the existing checked
    /// scalar-lane V4 schedule. The independent certificate gate is retained.
    /// This does not certify the complete graph error or planner correspondence.
    pub fn integer_checked_workspace(&self) -> Result<CheckedWorkspace<'_, true>> {
        self.checked_workspace_with::<true>()
    }
    fn checked_workspace_with<const INTEGER: bool>(&self) -> Result<CheckedWorkspace<'_, INTEGER>> {
        if !self.forward.iter().all(|s| match s.kind {
            Kind::Constant(_) | Kind::Add | Kind::Sub | Kind::Mul | Kind::Scale | Kind::Sum => true,
            Kind::Special { function, .. } => special_tag(function).is_some(),
            _ => false,
        }) {
            return Err("plan contains operations outside certified arithmetic scope");
        }
        Ok(CheckedWorkspace {
            engine: self.evaluation(AdmittedBackend::SCALAR),
            gradient: vec![0.; self.stats.gradient_elements],
            product: vec![0.; self.stats.gradient_elements],
            values: Vec::new(),
            tangents: Vec::new(),
            exact_words: if INTEGER && self.negation_graph.is_some() {
                vec![0; self.stats.input_elements]
            } else {
                Vec::new()
            },
            exact_directions: if INTEGER && self.negation_graph.is_some() {
                vec![0; self.stats.gradient_elements]
            } else {
                Vec::new()
            },
        })
    }
}
impl<const INTEGER: bool> CheckedWorkspace<'_, INTEGER> {
    /// Return the exact sparse graph result through the existing dense
    /// workspace buffers. The typed adapter, allocation and f64 conversion
    /// remain explicit implementation boundaries of the raw-word theorem.
    fn exact_graph(&mut self, inputs: &[f64], direction: Option<&[f64]>) -> Result<Option<f64>> {
        if !INTEGER {
            return Ok(None);
        }
        let Some(plan) = self.engine.plan.negation_graph else {
            return Ok(None);
        };
        if inputs.len() != self.exact_words.len() {
            return Err("input count mismatch");
        }
        for (word, input) in self.exact_words.iter_mut().zip(inputs) {
            *word = input.to_bits();
        }
        let dirs = if let Some(d) = direction {
            if d.len() != self.exact_directions.len() {
                return Err("direction count mismatch");
            }
            for (word, input) in self.exact_directions.iter_mut().zip(d) {
                *word = input.to_bits();
            }
            Some(self.exact_directions.as_slice())
        } else {
            None
        };
        let result = crate::v4_negation_graph::evaluate(plan, &self.exact_words, dirs)
            .ok_or("invalid exact negation graph request")?;
        if result.active_count != self.gradient.len() || result.active_count != self.product.len() {
            return Err("invalid exact negation gradient layout");
        }
        for (i, (g, h)) in self
            .gradient
            .iter_mut()
            .zip(self.product.iter_mut())
            .enumerate()
        {
            *g = f64::from_bits(
                result
                    .gradient_word(i)
                    .ok_or("invalid exact gradient index")?,
            );
            *h = f64::from_bits(result.hvp_word(i).ok_or("invalid exact HVP index")?);
        }
        Ok(Some(f64::from_bits(result.value)))
    }

    /// Checked forward-only execution. Local special primitives do not
    /// request derivatives; lane arithmetic uses only the checked value word.
    /// Storage retains the existing dual carrier for workspace reuse.
    pub fn value(&mut self, inputs: &[f64]) -> Result<&[f64]> {
        self.engine.forward(inputs, None, false)?;
        self.values.clear();
        self.values.extend(self.engine.plan.output.get(&self.engine.primal).iter().map(|x| x.value()));
        Ok(&self.values)
    }
    pub fn jvp(&mut self, inputs: &[f64], direction: &[f64]) -> Result<(&[f64], &[f64])> {
        self.engine.forward(inputs, Some(direction), false)?;
        self.values.clear();
        self.tangents.clear();
        for x in self.engine.plan.output.get(&self.engine.primal) {
            self.values.push(x.value());
            self.tangents.push(x.tangent());
        }
        Ok((&self.values, &self.tangents))
    }
    pub fn vjp(&mut self, inputs: &[f64], seed: &[f64]) -> Result<(&[f64], &[f64])> {
        self.engine.evaluate_seeded(inputs, seed)?;
        if self.engine.gradient.iter().any(|v| !v.finite()) {
            return Err("uncertified arithmetic result");
        }
        self.values.clear();
        self.values.extend(self.engine.plan.output.get(&self.engine.primal).iter().map(|x| x.value()));
        for (out, x) in self.gradient.iter_mut().zip(&self.engine.gradient) {
            *out = x.value();
        }
        Ok((&self.values, &self.gradient))
    }

    pub fn gradient(&mut self, inputs: &[f64]) -> Result<(f64, &[f64])> {
        if let Some(value) = self.exact_graph(inputs, None)? {
            return Ok((value, &self.gradient));
        }
        let (value, g) = self.engine.evaluate(inputs, None)?;
        if !value.finite() || g.iter().any(|v| !v.finite()) {
            return Err("uncertified arithmetic result");
        }
        for (o, &v) in self.gradient.iter_mut().zip(g) {
            *o = v.value();
        }
        Ok((value.value(), &self.gradient))
    }
    pub fn hvp(&mut self, inputs: &[f64], direction: &[f64]) -> Result<(f64, &[f64], &[f64])> {
        if let Some(value) = self.exact_graph(inputs, Some(direction))? {
            return Ok((value, &self.gradient, &self.product));
        }
        let (value, g) = self.engine.evaluate(inputs, Some(direction))?;
        if !value.finite() || g.iter().any(|v| !v.finite()) {
            return Err("uncertified arithmetic result");
        }
        for (i, &v) in g.iter().enumerate() {
            self.gradient[i] = v.value();
            self.product[i] = v.tangent();
        }
        Ok((value.value(), &self.gradient, &self.product))
    }
}
