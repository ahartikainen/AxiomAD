//! Opt-in hardware-specific calibration. A passing sample is NOT a certificate.
use super::{Kernel, Policy, Prepared, Workspace};
use crate::{EvalResult, Output, Prepared as Scalar};
use std::hint::black_box;
use std::time::Instant;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Backend {
    OrderedVector,
    ReassociatedVector,
    ScalarV2,
}

/// One caller-supplied calibration point. The same six vectors are requested
/// from all candidates. Subsequent points are NOT validated by calibration.
pub struct Sample<'a> {
    pub parameters: &'a [f64],
    pub inputs: &'a [f64],
    pub direction: &'a [f64],
    pub seed: &'a [f64],
    pub input_direction: &'a [f64],
    pub seed_direction: &'a [f64],
}
#[derive(Debug, Clone)]
pub struct Measurement {
    pub backend: Backend,
    pub prepare_ns: u128,
    pub warm_ns: Option<u128>,
    pub rejected: Option<String>,
}
impl Measurement {
    fn total(&self, n: u64) -> Option<u128> {
        Some(
            self.prepare_ns
                .saturating_add(self.warm_ns?.saturating_mul(n as u128)),
        )
    }
}

enum Candidate {
    Vector(Box<Prepared>, Box<Workspace>),
    Scalar(Scalar),
}
impl Candidate {
    fn evaluate(&mut self, s: &Sample<'_>) -> EvalResult<Output> {
        match self {
            Self::Vector(p, w) => {
                let a = p.run_with_workspace(
                    w,
                    Kernel::Auto,
                    s.parameters,
                    s.inputs,
                    s.direction,
                    s.seed,
                    s.input_direction,
                    s.seed_direction,
                )?;
                Ok(Output {
                    value: a.value.clone(),
                    jvp: a.jvp.clone(),
                    gradient: a.gradient.clone(),
                    hvp: a.hvp.clone(),
                    input_gradient: a.input_gradient.clone(),
                    input_hvp: a.input_hvp.clone(),
                })
            }
            Self::Scalar(p) => p.run(
                s.parameters,
                s.inputs,
                s.direction,
                s.seed,
                s.input_direction,
                s.seed_direction,
            ),
        }
    }
    // Measure the actual public owned-output path, including output copies.
    fn median(&mut self, s: &Sample<'_>, repeats: usize) -> EvalResult<u128> {
        let mut times = Vec::with_capacity(repeats);
        for _ in 0..repeats {
            let t = Instant::now();
            black_box(self.evaluate(black_box(s))?);
            times.push(t.elapsed().as_nanos());
        }
        times.sort_unstable();
        Ok(times[repeats / 2])
    }
}
fn agrees(a: &Output, b: &Output, atol: f64, rtol: f64) -> bool {
    [
        (&a.value, &b.value),
        (&a.jvp, &b.jvp),
        (&a.gradient, &b.gradient),
        (&a.hvp, &b.hvp),
        (&a.input_gradient, &b.input_gradient),
        (&a.input_hvp, &b.input_hvp),
    ]
    .into_iter()
    .all(|(a, b)| {
        a.len() == b.len()
            && a.iter().zip(b).all(|(&x, &y)| {
                let e = (x - y).abs();
                let bound = atol + rtol * y.abs();
                e.is_finite() && bound.is_finite() && e <= bound
            })
    })
}

/// Explicit adaptive mode, separate from the default Ordered numerical policy.
/// Chooses the measured minimum preparation + expected evaluations * warm time.
/// Timings depend on hardware/load, and results may have different rounding.
/// Candidates that disagree at the calibration point are rejected. There is
/// no implied error guarantee for other points; use the independent certifier.
pub struct AdaptivePrepared {
    chosen: Backend,
    candidate: Candidate,
    measurements: Vec<Measurement>,
}
impl AdaptivePrepared {
    pub fn calibrate(
        text: &str,
        data: &[f64],
        sample: &Sample<'_>,
        expected_evaluations: u64,
        repeats: usize,
        atol: f64,
        rtol: f64,
    ) -> EvalResult<Self> {
        if expected_evaluations == 0
            || !(3..=101).contains(&repeats)
            || !atol.is_finite()
            || !rtol.is_finite()
            || atol < 0.
            || rtol < 0.
        {
            return Err("invalid calibration settings".into());
        }
        let start = Instant::now();
        let ordered = Prepared::prepare(text, data, Policy::Ordered)?;
        let prep = start.elapsed().as_nanos();
        let stats = ordered.stats();
        // Bound scalar expansion; unsupported V3 is not lowered to V2.
        let try_scalar = text.lines().find(|s| !s.is_empty()) == Some("AXIOMAD 2")
            && stats.matvec_terms <= 200_000
            && stats.vector_slots <= 200_000;
        let mut best = Candidate::Vector(Box::new(ordered), Box::default());
        let reference = best.evaluate(sample)?;
        let warm = best.median(sample, repeats)?;
        let mut measurements = vec![Measurement {
            backend: Backend::OrderedVector,
            prepare_ns: prep,
            warm_ns: Some(warm),
            rejected: None,
        }];
        let mut chosen = Backend::OrderedVector;
        let mut best_cost = measurements[0].total(expected_evaluations).unwrap();
        for backend in [Backend::ReassociatedVector, Backend::ScalarV2] {
            if backend == Backend::ScalarV2 && !try_scalar {
                continue;
            }
            let start = Instant::now();
            let result = match backend {
                Backend::ReassociatedVector => Prepared::prepare(text, data, Policy::Reassociate)
                    .map(|p| Candidate::Vector(Box::new(p), Box::default())),
                Backend::ScalarV2 => Scalar::prepare(text, data).map(Candidate::Scalar),
                _ => unreachable!(),
            };
            let mut measure = Measurement {
                backend,
                prepare_ns: start.elapsed().as_nanos(),
                warm_ns: None,
                rejected: None,
            };
            match result {
                Err(e) => measure.rejected = Some(e),
                Ok(mut candidate) => match candidate.evaluate(sample) {
                    Err(e) => measure.rejected = Some(e),
                    Ok(r) if !agrees(&r, &reference, atol, rtol) => {
                        measure.rejected = Some("calibration output mismatch".into())
                    }
                    Ok(_) => match candidate.median(sample, repeats) {
                        Err(e) => measure.rejected = Some(e),
                        Ok(warm) => {
                            measure.warm_ns = Some(warm);
                            let cost = measure.total(expected_evaluations).unwrap();
                            if cost < best_cost {
                                best_cost = cost;
                                best = candidate;
                                chosen = backend;
                            }
                        }
                    },
                },
            }
            measurements.push(measure);
        }
        Ok(Self {
            chosen,
            candidate: best,
            measurements,
        })
    }
    pub fn backend(&self) -> Backend {
        self.chosen
    }
    pub fn measurements(&self) -> &[Measurement] {
        &self.measurements
    }
    pub fn run(&mut self, point: &Sample<'_>) -> EvalResult<Output> {
        self.candidate.evaluate(point)
    }
}
