//! Preparation-time folding of immutable constant-origin subgraphs.
//! Inactive inputs are NOT constants. Keep all dynamic instructions, even
//! disconnected ones, to preserve eager rejection. A nonfinite constant
//! computation is retained rather than folded or discarded.
use super::{
    check, dot, fixed_density, glm, row_dot, simd, softmax, special, Dual, Family, Input, Jet, Op,
    Plan, Result, Shape,
};

fn evaluate<T: Jet>(op: Op<'_>, a: &[T], b: &[T], shape: Shape) -> Result<Vec<T>> {
    let mut out = vec![T::c(0.); shape.width()?];
    match op {
        Op::Constant(..) => return Err("constant leaf"),
        Op::Add(..) => simd::scalar::<{ simd::ADD }, _>(&mut out, a, b, T::c(0.)),
        Op::Sub(..) => simd::scalar::<{ simd::SUB }, _>(&mut out, a, b, T::c(0.)),
        Op::Mul(..) => simd::scalar::<{ simd::MUL }, _>(&mut out, a, b, T::c(0.)),
        Op::Scale(..) => simd::scalar::<{ simd::SCALE }, _>(&mut out, b, b, a[0]),
        Op::Softmax(_) => softmax(a, &mut out)?,
        Op::Sum(_) => out[0] = a.iter().copied().fold(T::c(-0.0), |x, y| x + y),
        Op::NegHalfSquaredNorm(_) => out[0] = T::c(-0.5) * dot(a, a),
        Op::MatVec { matrix, .. } => {
            for (o, row) in out.iter_mut().zip(matrix.chunks_exact(a.len())) {
                *o = row_dot(row, a);
            }
        }
        Op::FixedNormal { matrix, y, .. } => {
            let mut sum = T::c(0.);
            for (row, &yi) in matrix.chunks_exact(a.len()).zip(y) {
                let r = row_dot(row, a) - T::c(yi);
                sum += r * r;
            }
            out[0] = T::c(-0.5) * sum;
        }
        Op::FixedDensity {
            density,
            coordinates,
            ..
        } => {
            out[0] = fixed_density(density, coordinates, a, None)?;
        }
        Op::Special { function, .. } => {
            out[0] = special(function, a, None)?;
        }
        Op::Glm {
            family, matrix, y, ..
        } => {
            let scale = if family == Family::NormalLogScale {
                b[0]
            } else {
                T::c(0.)
            };
            let inv = (-scale).exp();
            if !inv.finite() || inv.value() <= 0. {
                return Err("GLM scale outside finite domain");
            }
            out[0] = glm(family, matrix, y, a, scale, inv, None)?;
        }
    }
    check(&out)?;
    Ok(out)
}

/// Returns the folded plan and counts (folded operations, removed registers).
/// If no useful change is possible, returns None. The original plan has
/// already been admitted and must remain available as a fallback.
pub(super) fn fold(
    inputs: &[Input],
    ops: &[Op<'_>],
    output: usize,
    reuse: bool,
) -> Result<Option<(Plan, usize, usize)>> {
    let n = inputs.len();
    let mut shapes = inputs.iter().map(|i| i.shape).collect::<Vec<_>>();
    let mut values: Vec<Option<Vec<f64>>> = Vec::with_capacity(ops.len());
    let mut folded = 0;
    for &op in ops {
        let shape = op.infer(&shapes)?;
        shapes.push(shape);
        let get = |r: usize| -> Option<&[f64]> {
            let j = r.checked_sub(n)?;
            if let Op::Constant(_, v) = ops[j] {
                Some(v)
            } else {
                values[j].as_deref()
            }
        };
        let value = (|| -> Option<Vec<f64>> {
            if matches!(op, Op::Constant(..)) {
                return None;
            }
            let [a, b] = op.args();
            let a = match a {
                Some(r) => get(r)?,
                None => &[],
            };
            let b = match b {
                Some(r) => get(r)?,
                None => &[],
            };
            let primal = evaluate(op, a, b, shape).ok()?;
            // Folding is shared between first and mixed mode. Check both
            // evaluations; the mixed path must have identical finite primal
            // bits and numerical zero tangent (sign of zero is not promised).
            let da = a.iter().map(|&v| Dual::c(v)).collect::<Vec<_>>();
            let db = b.iter().map(|&v| Dual::c(v)).collect::<Vec<_>>();
            let dual = evaluate(op, &da, &db, shape).ok()?;
            if primal
                .iter()
                .zip(dual)
                .any(|(&v, d)| v.to_bits() != d.v.to_bits() || d.d != 0.)
            {
                return None;
            }
            Some(primal)
        })();
        folded += usize::from(value.is_some());
        values.push(value);
    }
    if folded == 0 {
        return Ok(None);
    }
    let fixed = |i: usize| matches!(ops[i], Op::Constant(..)) || values[i].is_some();
    let mut keep = vec![false; ops.len()];
    if let Some(i) = output.checked_sub(n) {
        keep[i] = true;
    }
    for i in (0..ops.len()).rev() {
        if !fixed(i) {
            // Deliberately retain dead dynamic or invalid constant-origin
            // operations: their nonfinite rejection is observable.
            keep[i] = true;
            for r in ops[i].args().into_iter().flatten() {
                if let Some(j) = r.checked_sub(n) {
                    keep[j] = true;
                }
            }
        }
    }
    let mut map = (0..n).map(Some).collect::<Vec<_>>();
    let mut rewritten = Vec::new();
    for (i, &op) in ops.iter().enumerate() {
        if !keep[i] {
            map.push(None);
            continue;
        }
        let new = n + rewritten.len();
        let op = if let Some(v) = &values[i] {
            Op::Constant(shapes[n + i], v)
        } else {
            super::optimize::remap(op, &map)?
        };
        rewritten.push(op);
        map.push(Some(new));
    }
    let plan = Plan::prepare(
        inputs,
        &rewritten,
        map[output].ok_or("folded output missing")?,
        reuse,
    )?;
    Ok(Some((plan, folded, ops.len() - rewritten.len())))
}
