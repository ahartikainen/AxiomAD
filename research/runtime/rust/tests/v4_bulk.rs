use axiomad_v2::v4_bulk::{Family, Input, Op, Plan, Shape};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
};

// Count allocations on only this test thread; other concurrently running tests
// cannot perturb the result. Instrumentation is test-only.
struct Counting;
thread_local! {
    static TRACK: Cell<bool> = const { Cell::new(false) };
    static CALLS: Cell<usize> = const { Cell::new(0) };
}
fn count() {
    let _ = TRACK.try_with(|t| {
        if t.get() {
            let _ = CALLS.try_with(|c| c.set(c.get() + 1));
        }
    });
}
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        count();
        unsafe { System.alloc(l) }
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        count();
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        count();
        unsafe { System.realloc(p, l, n) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static ALLOC: Counting = Counting;
fn active(shape: Shape) -> Input {
    Input {
        shape,
        active: true,
    }
}
fn inactive(shape: Shape) -> Input {
    Input {
        shape,
        active: false,
    }
}
fn close(a: f64, b: f64) {
    assert!((a - b).abs() <= 1e-10 * (1. + b.abs()), "{a} != {b}");
}
#[test]
fn shapes_and_resource_admission() {
    let x = active(Shape::Vector(3));
    let s = active(Shape::Scalar);
    assert!(Plan::prepare(&[x, s], &[Op::Add(0, 1)], 2, true).is_err());
    assert!(Plan::prepare(&[x, s], &[Op::Scale(0, 1)], 2, true).is_err());
    assert!(Plan::prepare(&[x], &[Op::Sum(1)], 1, true).is_err());
    assert!(Plan::prepare(&[x], &[], 0, true).is_err());
    assert!(Plan::prepare(&[active(Shape::Vector(0))], &[], 0, true).is_err());
    assert!(Plan::prepare(&[active(Shape::Vector(usize::MAX))], &[], 0, true).is_err());
    assert!(Plan::prepare(
        &[x],
        &[Op::MatVec {
            input: 0,
            rows: usize::MAX,
            matrix: &[]
        }],
        1,
        true
    )
    .is_err());
    assert!(Plan::prepare(
        &[x],
        &[Op::FixedNormal {
            input: 0,
            rows: 2,
            matrix: &[1.; 6],
            y: &[0.]
        }],
        1,
        true
    )
    .is_err());
    assert!(Plan::prepare(&[x], &[Op::Constant(Shape::Scalar, &[f64::NAN])], 1, true).is_err());
    assert!(Plan::prepare(
        &[active(Shape::Vector(600_000))],
        &[Op::Add(0, 0), Op::Sum(1)],
        2,
        true
    )
    .is_err());
}
#[test]
fn repeated_references_and_active_scale() {
    // s*sum((x+x)^2) + sum(x) - s*s, with an inactive input and
    // a disconnected active input which still has a zero exported gradient.
    let ins = [
        active(Shape::Vector(3)),
        active(Shape::Scalar),
        inactive(Shape::Scalar),
        active(Shape::Vector(2)),
    ];
    let ops = [
        Op::Add(0, 0),
        Op::Mul(4, 4),
        Op::Sum(5),
        Op::Scale(1, 6),
        Op::Sum(0),
        Op::Add(7, 8),
        Op::Mul(1, 1),
        Op::Sub(9, 10),
        Op::Sum(3),
    ];
    let p = Plan::prepare(&ins, &ops, 11, true).unwrap();
    let f = Plan::prepare(&ins, &ops, 11, false).unwrap();
    assert!(p.stats().adjoint_slots < f.stats().adjoint_slots);
    let (mut w, mut v) = (p.workspace(), f.workspace());
    for i in 0..100 {
        let a = i as f64 / 19. - 2.;
        let x = [a, 2. - a, a * a];
        let s = a - 0.1;
        let inp = [x[0], x[1], x[2], s, 7., 9., 8.];
        let (y, g) = w.gradient(&inp).unwrap();
        let (z, h) = v.gradient(&inp).unwrap();
        assert_eq!(y.to_bits(), z.to_bits());
        assert!(g.iter().zip(h).all(|(a, b)| a.to_bits() == b.to_bits()));
        let q = 4. * x.iter().map(|x| x * x).sum::<f64>();
        close(y, s * q + x.iter().sum::<f64>() - s * s);
        for (gi, xi) in g.iter().zip(x) {
            close(*gi, 8. * s * xi + 1.);
        }
        close(g[3], q - 2. * s);
        assert_eq!(&g[4..], &[0., 0.]);
    }
}
#[test]
fn random_dense_normal_matches_expansion_and_analytic_gradient() {
    let mut seed = 98765u64;
    let mut draw = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((seed >> 32) % 2001) as f64 / 1000. - 1.
    };
    for rows in [1, 3, 11, 33] {
        for cols in [1, 2, 3, 4, 7, 8] {
            let m = (0..rows * cols).map(|_| draw()).collect::<Vec<_>>();
            let y = (0..rows).map(|_| draw()).collect::<Vec<_>>();
            let input = [active(Shape::Vector(cols))];
            let fused = Plan::prepare(
                &input,
                &[Op::FixedNormal {
                    input: 0,
                    rows,
                    matrix: &m,
                    y: &y,
                }],
                1,
                true,
            )
            .unwrap();
            let generic = Plan::prepare(
                &input,
                &[
                    Op::MatVec {
                        input: 0,
                        rows,
                        matrix: &m,
                    },
                    Op::Constant(Shape::Vector(rows), &y),
                    Op::Sub(1, 2),
                    Op::NegHalfSquaredNorm(3),
                ],
                4,
                true,
            )
            .unwrap();
            let full = Plan::prepare(
                &input,
                &[
                    Op::MatVec {
                        input: 0,
                        rows,
                        matrix: &m,
                    },
                    Op::Constant(Shape::Vector(rows), &y),
                    Op::Sub(1, 2),
                    Op::Mul(3, 3),
                    Op::Sum(4),
                    Op::Constant(Shape::Scalar, &[-0.5]),
                    Op::Scale(6, 5),
                ],
                7,
                false,
            )
            .unwrap();
            let (mut a, mut b, mut c) = (fused.workspace(), generic.workspace(), full.workspace());
            for _ in 0..32 {
                let x = (0..cols).map(|_| draw()).collect::<Vec<_>>();
                let (av, ag) = a.gradient(&x).unwrap();
                let (bv, bg) = b.gradient(&x).unwrap();
                let (cv, cg) = c.gradient(&x).unwrap();
                close(av, bv);
                close(av, cv);
                let mut target = 0.;
                let mut grad = vec![0.; cols];
                for (row, &yi) in m.chunks_exact(cols).zip(&y) {
                    let r = (0..cols).map(|j| row[j] * x[j]).sum::<f64>() - yi;
                    target -= 0.5 * r * r;
                    for j in 0..cols {
                        grad[j] -= r * row[j];
                    }
                }
                close(av, target);
                for j in 0..cols {
                    close(ag[j], bg[j]);
                    close(ag[j], cg[j]);
                    close(ag[j], grad[j]);
                }
            }
            assert!(fused.stats().primal_slots <= cols + 1);
            assert!(fused.stats().adjoint_slots <= cols + 1);
        }
    }
}
#[test]
fn no_stale_adjoint_after_rejection_and_no_heap_calls() {
    let ins = [active(Shape::Vector(3))];
    let ops = [Op::Mul(0, 0), Op::Sum(1), Op::Mul(2, 2), Op::Add(3, 2)];
    let p = Plan::prepare(&ins, &ops, 4, true).unwrap();
    let mut w = p.workspace();
    let expected = w.gradient(&[1., 2., 3.]).unwrap();
    assert_eq!(expected, (210., &[58., 116., 174.][..]));
    CALLS.with(|c| c.set(0));
    TRACK.with(|t| t.set(true));
    for _ in 0..50 {
        assert!(w.gradient(&[f64::MAX, 0., 0.]).is_err());
        assert!(w.gradient(&[f64::NAN, 0., 0.]).is_err());
        assert!(w.gradient(&[]).is_err());
        assert_eq!(w.gradient(&[0., 0., 0.]).unwrap(), (0., &[0.; 3][..]));
        assert_eq!(
            w.gradient(&[1., 2., 3.]).unwrap(),
            (210., &[58., 116., 174.][..])
        );
    }
    TRACK.with(|t| t.set(false));
    assert_eq!(CALLS.with(Cell::get), 0);
}
#[test]
fn inactive_output_and_early_output() {
    let ins = [active(Shape::Scalar), inactive(Shape::Scalar)];
    let ops = [Op::Mul(0, 0), Op::Add(0, 2), Op::Sum(1)];
    for reuse in [false, true] {
        let p = Plan::prepare(&ins, &ops, 0, reuse).unwrap();
        assert_eq!(p.workspace().gradient(&[2., 3.]).unwrap(), (2., &[1.][..]));
        let p = Plan::prepare(&ins, &ops, 4, reuse).unwrap();
        assert_eq!(p.workspace().gradient(&[2., 3.]).unwrap(), (3., &[0.][..]));
    }
}

#[test]
fn reverse_overflow_recovery() {
    let ins = [active(Shape::Scalar), inactive(Shape::Scalar)];
    let ops = [Op::Mul(0, 1), Op::Mul(2, 1)];
    let p = Plan::prepare(&ins, &ops, 3, true).unwrap();
    let mut w = p.workspace();
    assert!(w.gradient(&[0., 1e308]).is_err()); // finite primal, infinite pullback
    assert_eq!(w.gradient(&[1., 2.]).unwrap(), (4., &[4.][..]));
    assert!(w.gradient(&[0., 1e308]).is_err());
    assert_eq!(w.gradient(&[0., 0.]).unwrap(), (0., &[0.][..]));
}

// Independent, dense forward AD oracle. It retains all registers and uses
// product-rule tangents, no lifetime planner, no reverse scores or adjoints.
#[derive(Clone, Copy)]
struct Dual {
    v: f64,
    d: [f64; 4],
    h: [[f64; 4]; 4],
}
impl Dual {
    fn c(v: f64) -> Self {
        Self {
            v,
            d: [0.; 4],
            h: [[0.; 4]; 4],
        }
    }
    fn add(self, b: Self) -> Self {
        Self {
            v: self.v + b.v,
            d: std::array::from_fn(|j| self.d[j] + b.d[j]),
            h: std::array::from_fn(|j| std::array::from_fn(|k| self.h[j][k] + b.h[j][k])),
        }
    }
    fn sub(self, b: Self) -> Self {
        Self {
            v: self.v - b.v,
            d: std::array::from_fn(|j| self.d[j] - b.d[j]),
            h: std::array::from_fn(|j| std::array::from_fn(|k| self.h[j][k] - b.h[j][k])),
        }
    }
    fn mul(self, b: Self) -> Self {
        Self {
            v: self.v * b.v,
            d: std::array::from_fn(|j| self.d[j] * b.v + self.v * b.d[j]),
            h: std::array::from_fn(|j| {
                std::array::from_fn(|k| {
                    self.h[j][k] * b.v
                        + self.v * b.h[j][k]
                        + self.d[j] * b.d[k]
                        + self.d[k] * b.d[j]
                })
            }),
        }
    }
}
fn reference(ops: &[Op<'_>], x: &[f64], output: usize) -> Dual {
    let mut regs = vec![
        x[..3]
            .iter()
            .enumerate()
            .map(|(i, &v)| {
                let mut d = Dual::c(v);
                d.d[i] = 1.;
                d
            })
            .collect::<Vec<_>>(),
        vec![Dual {
            v: x[3],
            d: [0., 0., 0., 1.],
            h: [[0.; 4]; 4],
        }],
        x[4..].iter().copied().map(Dual::c).collect(),
    ];
    for &op in ops {
        let v = match op {
            Op::Constant(_, a) => a.iter().copied().map(Dual::c).collect(),
            Op::Add(a, b) => regs[a]
                .iter()
                .zip(&regs[b])
                .map(|(&a, &b)| a.add(b))
                .collect(),
            Op::Sub(a, b) => regs[a]
                .iter()
                .zip(&regs[b])
                .map(|(&a, &b)| a.sub(b))
                .collect(),
            Op::Mul(a, b) => regs[a]
                .iter()
                .zip(&regs[b])
                .map(|(&a, &b)| a.mul(b))
                .collect(),
            Op::Scale(a, b) => regs[b].iter().map(|&v| regs[a][0].mul(v)).collect(),
            Op::Sum(a) => vec![regs[a].iter().copied().fold(Dual::c(0.), Dual::add)],
            Op::NegHalfSquaredNorm(a) => {
                vec![Dual::c(-0.5).mul(regs[a].iter().fold(Dual::c(0.), |s, &v| s.add(v.mul(v))))]
            }
            Op::MatVec { input, matrix, .. } => matrix
                .chunks_exact(regs[input].len())
                .map(|r| {
                    r.iter()
                        .zip(&regs[input])
                        .fold(Dual::c(0.), |s, (&m, &x)| s.add(Dual::c(m).mul(x)))
                })
                .collect(),
            Op::Glm { .. } | Op::FixedDensity { .. } | Op::Special { .. } | Op::Softmax(_) => {
                panic!("density checked by separate oracle")
            }
            Op::FixedNormal {
                input, matrix, y, ..
            } => vec![
                Dual::c(-0.5).mul(matrix.chunks_exact(regs[input].len()).zip(y).fold(
                    Dual::c(0.),
                    |s, (r, &y)| {
                        let e = r
                            .iter()
                            .zip(&regs[input])
                            .fold(Dual::c(0.), |v, (&m, &x)| v.add(Dual::c(m).mul(x)))
                            .sub(Dual::c(y));
                        s.add(e.mul(e))
                    },
                )),
            ],
        };
        regs.push(v);
    }
    regs[output][0]
}
#[test]
fn randomized_shaped_dags_match_dense_forward_ad() {
    let ins = [
        active(Shape::Vector(3)),
        active(Shape::Scalar),
        inactive(Shape::Vector(3)),
    ];
    let m = [0.1, 0.2, -0.1, 0.1, 0., 0.2, -0.1, -0.2, 0.1];
    let y = [0.1, 0.2, 0.3];
    let mut seed = 123456u64;
    let mut draw = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 32) as usize
    };
    for _ in 0..32 {
        let mut vv = vec![0, 2];
        let mut ss = vec![1];
        let mut ops = vec![];
        for k in 0..40 {
            let (a, b) = (vv[draw() % vv.len()], vv[draw() % vv.len()]);
            let (c, d) = (ss[draw() % ss.len()], ss[draw() % ss.len()]);
            let (op, scalar) = match draw() % 10 {
                0 => (Op::Add(a, b), false),
                1 => (Op::Sub(a, b), false),
                2 => (Op::Mul(a, b), false),
                3 => (Op::Scale(c, a), false),
                4 => (
                    Op::MatVec {
                        input: a,
                        rows: 3,
                        matrix: &m,
                    },
                    false,
                ),
                5 => (Op::Sum(a), true),
                6 => (Op::NegHalfSquaredNorm(a), true),
                7 => (
                    Op::FixedNormal {
                        input: a,
                        rows: 3,
                        matrix: &m,
                        y: &y,
                    },
                    true,
                ),
                8 => (Op::Add(c, d), true),
                _ => (Op::Mul(c, d), true),
            };
            ops.push(op);
            if scalar {
                ss.push(3 + k);
            } else {
                vv.push(3 + k);
            }
        }
        let output = *ss.last().unwrap();
        let p = Plan::prepare(&ins, &ops, output, true).unwrap();
        let q = Plan::prepare(&ins, &ops, output, false).unwrap();
        let (mut w, mut v) = (p.workspace(), q.workspace());
        let (mut mw, mut mv) = (p.mixed_workspace(), q.mixed_workspace());
        for _ in 0..16 {
            let x: [f64; 7] = std::array::from_fn(|_| (draw() % 201) as f64 / 1000. - 0.1);
            let (a, g) = w.gradient(&x).unwrap();
            let (b, h) = v.gradient(&x).unwrap();
            let r = reference(&ops, &x, output);
            assert_eq!(a.to_bits(), b.to_bits());
            assert!(g.iter().zip(h).all(|(a, b)| a.to_bits() == b.to_bits()));
            close(a, r.v);
            for (&g, &d) in g.iter().zip(&r.d) {
                close(g, d);
            }
            let direction: [f64; 4] = std::array::from_fn(|_| (draw() % 201) as f64 / 100. - 1.);
            let (c, mg, mh) = mw.hvp(&x, &direction).unwrap();
            let (e, ng, nh) = mv.hvp(&x, &direction).unwrap();
            assert_eq!(a.to_bits(), c.to_bits());
            assert_eq!(c.to_bits(), e.to_bits());
            for j in 0..4 {
                assert_eq!(mg[j].to_bits(), g[j].to_bits());
                assert_eq!(mg[j].to_bits(), ng[j].to_bits());
                assert_eq!(mh[j].to_bits(), nh[j].to_bits());
                close(
                    mh[j],
                    r.h[j].iter().zip(direction).map(|(&v, d)| v * d).sum(),
                );
            }
        }
    }
}

/// Independent analytic likelihood/HVP oracle for ordinary ranges. No dual
/// numbers, no reverse schedule, no reuse of the native stable branches.
fn glm_reference(
    family: Family,
    m: &[f64],
    y: &[f64],
    x: &[f64],
    d: &[f64],
    cols: usize,
) -> (f64, Vec<f64>, Vec<f64>) {
    let mut value = 0.;
    let mut g = vec![0.; x.len()];
    let mut h = vec![0.; x.len()];
    for (row, &yi) in m.chunks_exact(cols).zip(y) {
        let eta = row.iter().zip(x).map(|(&a, &b)| a * b).sum::<f64>();
        let de = row.iter().zip(d).map(|(&a, &b)| a * b).sum::<f64>();
        let (l, s, ds) = match family {
            Family::NormalLogScale => {
                let a = (-2. * x[cols]).exp();
                let r = eta - yi;
                let v = a * r * r;
                g[cols] += v - 1.;
                h[cols] += 2. * a * r * (de - r * d[cols]);
                (-0.5 * v - x[cols], -a * r, -a * (de - 2. * r * d[cols]))
            }
            Family::BernoulliLogit => {
                let p = 1. / (1. + (-eta).exp());
                (yi * eta - eta.exp().ln_1p(), yi - p, -p * (1. - p) * de)
            }
            Family::PoissonLog => {
                let e = eta.exp();
                (yi * eta - e, yi - e, -e * de)
            }
        };
        value += l;
        for j in 0..cols {
            g[j] += s * row[j];
            h[j] += ds * row[j];
        }
    }
    (value, g, h)
}
#[test]
fn glm_scores_and_hvps_match_independent_formulas() {
    let mut seed = 43521u64;
    let mut draw = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((seed >> 32) % 2001) as f64 / 1000. - 1.
    };
    for family in [
        Family::NormalLogScale,
        Family::BernoulliLogit,
        Family::PoissonLog,
    ] {
        for cols in [1, 2, 3, 4, 7, 8] {
            for rows in [1, 13] {
                let m = (0..cols * rows).map(|_| draw()).collect::<Vec<_>>();
                let y = (0..rows)
                    .map(|i| match family {
                        Family::NormalLogScale => draw(),
                        Family::BernoulliLogit => (i % 2) as f64,
                        Family::PoissonLog => (i % 7) as f64,
                    })
                    .collect::<Vec<_>>();
                let normal = family == Family::NormalLogScale;
                let mut ins = vec![active(Shape::Vector(cols))];
                if normal {
                    ins.push(active(Shape::Scalar));
                }
                let op = Op::Glm {
                    family,
                    input: 0,
                    log_scale: normal.then_some(1),
                    rows,
                    matrix: &m,
                    y: &y,
                };
                let p = Plan::prepare(&ins, &[op], ins.len(), true).unwrap();
                let mut w = p.workspace();
                let mut mixed = p.mixed_workspace();
                for _ in 0..16 {
                    let x = (0..cols + usize::from(normal))
                        .map(|_| draw())
                        .collect::<Vec<_>>();
                    let d = (0..x.len()).map(|_| draw()).collect::<Vec<_>>();
                    let (v, g) = w.gradient(&x).unwrap();
                    let (vv, gg, hh) = mixed.hvp(&x, &d).unwrap();
                    let (a, b, c) = glm_reference(family, &m, &y, &x, &d, cols);
                    close(v, a);
                    assert_eq!(v.to_bits(), vv.to_bits());
                    for j in 0..x.len() {
                        close(g[j], b[j]);
                        assert_eq!(g[j].to_bits(), gg[j].to_bits());
                        close(hh[j], c[j]);
                    }
                }
            }
        }
    }
}
#[test]
fn glm_domains_tails_and_recovery() {
    let input = [active(Shape::Vector(1))];
    for (family, y) in [
        (Family::BernoulliLogit, 2.),
        (Family::PoissonLog, -1.),
        (Family::PoissonLog, 0.5),
        (Family::PoissonLog, 2147483648.),
    ] {
        assert!(Plan::prepare(
            &input,
            &[Op::Glm {
                family,
                input: 0,
                log_scale: None,
                rows: 1,
                matrix: &[1.],
                y: &[y]
            }],
            1,
            true
        )
        .is_err());
    }
    assert!(Plan::prepare(
        &input,
        &[Op::Glm {
            family: Family::NormalLogScale,
            input: 0,
            log_scale: None,
            rows: 1,
            matrix: &[1.],
            y: &[0.]
        }],
        1,
        true
    )
    .is_err());
    assert!(Plan::prepare(
        &input,
        &[Op::Glm {
            family: Family::NormalLogScale,
            input: 0,
            log_scale: Some(0),
            rows: 1,
            matrix: &[1.],
            y: &[0.]
        }],
        1,
        true
    )
    .is_err());
    for y in [0., 1.] {
        let p = Plan::prepare(
            &input,
            &[Op::Glm {
                family: Family::BernoulliLogit,
                input: 0,
                log_scale: None,
                rows: 1,
                matrix: &[1.],
                y: &[y],
            }],
            1,
            true,
        )
        .unwrap();
        let mut w = p.mixed_workspace();
        let (v, g, h) = w.hvp(&[if y == 1. { 50. } else { -50. }], &[1.]).unwrap();
        assert!(v < 0. && v.abs() < 1e-20 && h[0] < 0. && h[0].abs() < 1e-20);
        assert!(g[0].abs() > 0. && g[0].abs() < 1e-20);
        let (v, g, h) = w.hvp(&[0.], &[1.]).unwrap();
        close(v, -2f64.ln());
        close(g[0], y - 0.5);
        close(h[0], -0.25);
        for eta in [-1000., 1000.] {
            assert!(w.hvp(&[eta], &[1.]).is_ok());
        }
    }
    let p = Plan::prepare(
        &input,
        &[Op::Glm {
            family: Family::PoissonLog,
            input: 0,
            log_scale: None,
            rows: 1,
            matrix: &[1.],
            y: &[2.],
        }],
        1,
        true,
    )
    .unwrap();
    let mut w = p.mixed_workspace();
    assert!(w.hvp(&[1000.], &[1.]).is_err());
    assert!(w.hvp(&[0.], &[f64::NAN]).is_err());
    assert!(w.hvp(&[0.], &[]).is_err());
    assert_eq!(w.hvp(&[0.], &[1.]).unwrap(), (-1., &[1.][..], &[-1.][..]));
    let n = Plan::prepare(
        &[input[0], active(Shape::Scalar)],
        &[Op::Glm {
            family: Family::NormalLogScale,
            input: 0,
            log_scale: Some(1),
            rows: 1,
            matrix: &[1.],
            y: &[0.],
        }],
        2,
        true,
    )
    .unwrap();
    let mut mw = n.mixed_workspace();
    for scale in [-1000., 1000.] {
        assert!(mw.hvp(&[1., scale], &[1., 1.]).is_err());
    }
    assert_eq!(
        mw.hvp(&[1., 0.], &[1., 0.]).unwrap(),
        (-0.5, &[-1., 0.][..], &[-1., 2.][..])
    );
}
#[test]
fn composed_glm_and_inactive_inputs_no_heap_calls() {
    // l=(normal(beta, log_scale) + logistic(beta))^2. Seed tangent must
    // propagate through both fused scores; beta inactive, scale active.
    let ins = [
        inactive(Shape::Vector(1)),
        active(Shape::Scalar),
        active(Shape::Scalar),
    ];
    let ops = [
        Op::Glm {
            family: Family::NormalLogScale,
            input: 0,
            log_scale: Some(1),
            rows: 1,
            matrix: &[1.],
            y: &[0.],
        },
        Op::Glm {
            family: Family::BernoulliLogit,
            input: 0,
            log_scale: None,
            rows: 1,
            matrix: &[1.],
            y: &[1.],
        },
        Op::Add(3, 4),
        Op::Mul(5, 5),
    ];
    let p = Plan::prepare(&ins, &ops, 6, true).unwrap();
    let mut w = p.mixed_workspace();
    let x: [f64; 3] = [0.5, 0.2, 17.];
    let d = [0.7, 99.];
    let a = (-2. * x[1]).exp() * x[0] * x[0];
    let l = -0.5 * a - x[1] - (-x[0]).exp().ln_1p();
    let g = a - 1.;
    let h = -2. * a * d[0];
    let expected = (l * l, 2. * l * g, 2. * (g * g * d[0] + l * h));
    CALLS.with(|c| c.set(0));
    TRACK.with(|t| t.set(true));
    for _ in 0..50 {
        assert!(w.hvp(&[0.5, -1000., 17.], &d).is_err());
        let (v, g, h) = w.hvp(&x, &d).unwrap();
        close(v, expected.0);
        close(g[0], expected.1);
        close(h[0], expected.2);
        assert_eq!(g[1], 0.);
        assert_eq!(h[1], 0.);
    }
    TRACK.with(|t| t.set(false));
    assert_eq!(CALLS.with(Cell::get), 0);
}

#[test]
fn automatic_fusion_preserves_composed_gradient_and_hvp() {
    use axiomad_v2::v4_bulk::OptimizationOptions;
    let x = [1., 2., -1., 3., 0.5, 0.];
    let y = [0.2, 1., -2.];
    let ins = [active(Shape::Vector(2)), active(Shape::Scalar)];
    for reverse in [false, true] {
        let ops = [
            Op::MatVec {
                input: 0,
                rows: 3,
                matrix: &x,
            },
            Op::Constant(Shape::Vector(3), &y),
            if reverse {
                Op::Sub(3, 2)
            } else {
                Op::Sub(2, 3)
            },
            Op::NegHalfSquaredNorm(4),
            Op::Scale(1, 5),
            Op::Mul(6, 6),
        ];
        let baseline = Plan::prepare(&ins, &ops, 7, true).unwrap();
        let (p, report) =
            Plan::prepare_optimized(&ins, &ops, 7, true, OptimizationOptions::default()).unwrap();
        assert_eq!(report.fused_normals, 1);
        assert_eq!(report.removed_registers, 3);
        assert_eq!(p.stats().forward_ops, 3);
        let mut a = baseline.mixed_workspace();
        let mut b = p.mixed_workspace();
        for k in -10..=10 {
            let q = [f64::from(k) * 0.1, 0.8, 1.2];
            let d = [0.1, -0.3, 0.2];
            let (v, g, h) = a.hvp(&q, &d).unwrap();
            let (vv, gg, hh) = b.hvp(&q, &d).unwrap();
            close(v, vv);
            for i in 0..3 {
                close(g[i], gg[i]);
                close(h[i], hh[i]);
            }
        }
        // Additional consumer after the declared scalar output: still shared.
        let shared = [ops[0], ops[1], ops[2], ops[3], Op::Sum(2)];
        let (p, r) =
            Plan::prepare_optimized(&ins, &shared, 5, true, OptimizationOptions::default())
                .unwrap();
        assert_eq!(r.fused_normals, 0);
        assert_eq!(p.stats().forward_ops, 5);
        // Exported residual via an additional reduction is also shared.
        let shared = [ops[0], ops[1], ops[2], ops[3], Op::Sum(4), Op::Add(5, 6)];
        let (_, r) =
            Plan::prepare_optimized(&ins, &shared, 7, true, OptimizationOptions::default())
                .unwrap();
        assert_eq!(r.fused_normals, 0);
    }
    let malformed = [Op::NegHalfSquaredNorm(100)];
    assert!(
        Plan::prepare_optimized(&ins, &malformed, 2, true, OptimizationOptions::default()).is_err()
    );
}

#[test]
fn augmented_qr_matches_direct_including_original_scale_count() {
    use axiomad_v2::v4_bulk::OptimizationOptions;
    // Include rank deficiency, a zero column and a wide (non-specialized)
    // case. Directional scale derivatives must keep the original N term.
    for p in [1, 2, 4, 7, 8] {
        for rank_deficient in [false, true] {
            let rows = 97;
            let mut state = 579u64;
            let mut draw = || {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                ((state >> 32) % 2001) as f64 / 1000. - 1.
            };
            let mut x = (0..rows * p).map(|_| draw()).collect::<Vec<_>>();
            if rank_deficient {
                for r in x.chunks_exact_mut(p) {
                    r[p - 1] = if p > 2 { r[0] } else { 0. };
                }
            }
            let y = (0..rows).map(|_| draw()).collect::<Vec<_>>();
            for active_scale in [false, true] {
                let mut ins = vec![active(Shape::Vector(p))];
                if active_scale {
                    ins.push(active(Shape::Scalar));
                }
                let op = if active_scale {
                    Op::Glm {
                        family: Family::NormalLogScale,
                        input: 0,
                        log_scale: Some(1),
                        rows,
                        matrix: &x,
                        y: &y,
                    }
                } else {
                    Op::FixedNormal {
                        input: 0,
                        rows,
                        matrix: &x,
                        y: &y,
                    }
                };
                let base = Plan::prepare(&ins, &[op], ins.len(), true).unwrap();
                let (opt, report) = Plan::prepare_optimized(
                    &ins,
                    &[op],
                    ins.len(),
                    true,
                    OptimizationOptions {
                        normal_gram_tolerance: Some(1e-8),
                        ..Default::default()
                    },
                )
                .unwrap();
                assert!(!report.fell_back);
                let c = &report.compression[0];
                assert!(c.accepted, "{c:?}");
                assert_eq!(c.factor_rows, p + 1);
                assert!(c.max_gram_error.unwrap() <= 1e-8);
                assert!(opt.constant_bytes() < base.constant_bytes());
                let mut a = base.mixed_workspace();
                let mut b = opt.mixed_workspace();
                let mut grad = opt.workspace();
                let dim = p + usize::from(active_scale);
                for _ in 0..16 {
                    let q = (0..dim).map(|_| draw()).collect::<Vec<_>>();
                    let d = (0..dim).map(|_| draw()).collect::<Vec<_>>();
                    let (v, g, h) = a.hvp(&q, &d).unwrap();
                    let (vv, gg, hh) = b.hvp(&q, &d).unwrap();
                    let (vg, g1) = grad.gradient(&q).unwrap();
                    close(v, vv);
                    close(vg, vv);
                    for i in 0..dim {
                        close(g[i], gg[i]);
                        close(h[i], hh[i]);
                        close(g1[i], gg[i]);
                    }
                }
                let q = vec![0.1; dim];
                let d = vec![0.2; dim];
                CALLS.with(|c| c.set(0));
                TRACK.with(|t| t.set(true));
                for _ in 0..5 {
                    assert!(b.hvp(&q, &[]).is_err());
                    assert!(b.hvp(&q, &d).is_ok());
                    assert!(grad.gradient(&q).is_ok());
                }
                TRACK.with(|t| t.set(false));
                assert_eq!(CALLS.with(Cell::get), 0);
            }
        }
    }
}

#[test]
fn qr_admission_and_rejection_are_explicit() {
    use axiomad_v2::v4_bulk::OptimizationOptions;
    let ins = [active(Shape::Vector(1))];
    let x = [1., 2., 3., 4.];
    let y = [1., 1., 1., 1.];
    let op = Op::FixedNormal {
        input: 0,
        rows: 4,
        matrix: &x,
        y: &y,
    };
    let option = |tol| OptimizationOptions {
        normal_gram_tolerance: Some(tol),
        ..Default::default()
    };
    let (p, r) = Plan::prepare_optimized(&ins, &[op], 1, true, option(0.)).unwrap();
    assert!(!r.compression[0].accepted);
    assert!(r.compression[0].max_gram_error.unwrap() > 0.);
    assert!(r.compression[0].factor.is_none());
    assert_eq!(p.stats().constant_elements, 8);
    for tol in [-1., f64::NAN, f64::INFINITY] {
        assert!(Plan::prepare_optimized(&ins, &[op], 1, true, option(tol)).is_err());
    }
    let short = Op::FixedNormal {
        input: 0,
        rows: 2,
        matrix: &x[..2],
        y: &y[..2],
    };
    let (_, r) = Plan::prepare_optimized(&ins, &[short], 1, true, option(1e-8)).unwrap();
    assert!(!r.compression[0].accepted);
    assert!(r.compression[0].reason.is_some());
    let bad = Op::FixedNormal {
        input: 0,
        rows: 4,
        matrix: &[f64::MAX; 4],
        y: &y,
    };
    let (_, r) = Plan::prepare_optimized(&ins, &[bad], 1, true, option(1e-8)).unwrap();
    assert!(!r.compression[0].accepted);
    let (_, r) =
        Plan::prepare_optimized(&ins, &[op], 1, true, OptimizationOptions::default()).unwrap();
    assert!(r.compression.is_empty());
}

#[test]
fn qr_rewrite_preserves_multiple_regions_and_downstream_seeds() {
    use axiomad_v2::v4_bulk::OptimizationOptions;
    let x = [1., 2., 2., 0., 3., -1., 4., 2., 5., 1., 6., 0.];
    let y = [2., 3., 5., 4., 6., 8.];
    // Inactive scalar data mixed with active input. Two compressed regions
    // feed the same downstream nonlinear node and the scale is shared.
    let ins = [
        active(Shape::Vector(2)),
        active(Shape::Scalar),
        inactive(Shape::Scalar),
    ];
    let ops = [
        Op::MatVec {
            input: 0,
            rows: 6,
            matrix: &x,
        },
        Op::Constant(Shape::Vector(6), &y),
        Op::Sub(3, 4),
        Op::NegHalfSquaredNorm(5),
        Op::Glm {
            family: Family::NormalLogScale,
            input: 0,
            log_scale: Some(1),
            rows: 6,
            matrix: &x,
            y: &y,
        },
        Op::Scale(2, 7),
        Op::Add(6, 8),
        Op::Mul(9, 9),
    ];
    let base = Plan::prepare(&ins, &ops, 10, true).unwrap();
    let (opt, r) = Plan::prepare_optimized(
        &ins,
        &ops,
        10,
        true,
        OptimizationOptions {
            normal_gram_tolerance: Some(1e-8),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(r.fused_normals, 1);
    assert_eq!(r.compression.len(), 2);
    assert!(r.compression.iter().all(|c| c.accepted));
    let mut a = base.mixed_workspace();
    let mut b = opt.mixed_workspace();
    for i in -5..=5 {
        let q = [f64::from(i) * 0.1, 0.2, 0.3, 1.2];
        let d = [0.1, 0.2, 0.3];
        let (v, g, h) = a.hvp(&q, &d).unwrap();
        let (vv, gg, hh) = b.hvp(&q, &d).unwrap();
        close(v, vv);
        for j in 0..3 {
            close(g[j], gg[j]);
            close(h[j], hh[j]);
        }
    }
}

#[test]
fn simd_graph_matches_scalar_and_recovers_without_allocation() {
    use axiomad_v2::v4_bulk::SimdBackend;
    for n in [1, 15, 16, 17, 31, 32, 33, 63, 65, 1025] {
        let ins = [
            active(Shape::Vector(n)),
            active(Shape::Vector(n)),
            active(Shape::Scalar),
        ];
        let ops = [
            Op::Add(0, 1),
            Op::Sub(3, 0),
            Op::Mul(3, 4),
            Op::Scale(2, 5),
            Op::NegHalfSquaredNorm(6),
            Op::Sum(3),
            Op::Add(7, 8),
        ];
        let plan = Plan::prepare(&ins, &ops, 9, true).unwrap();
        let mut scalar = plan.workspace_with_backend(SimdBackend::Scalar).unwrap();
        let mut params = (0..2 * n + 1)
            .map(|i| (i % 83) as f64 / 31. - 1.)
            .collect::<Vec<_>>();
        params[0] = -0.;
        params[n] = f64::from_bits(1);
        let (f, g) = scalar.gradient(&params).unwrap();
        let g = g.to_vec();
        for backend in [SimdBackend::Avx2, SimdBackend::Avx512] {
            if !backend.available() {
                assert!(plan.workspace_with_backend(backend).is_err());
                continue;
            }
            let mut w = plan.workspace_with_backend(backend).unwrap();
            CALLS.with(|c| c.set(0));
            TRACK.with(|t| t.set(true));
            for _ in 0..4 {
                assert!(w.gradient(&[]).is_err());
                let (v, h) = w.gradient(&params).unwrap();
                assert_eq!(v.to_bits(), f.to_bits());
                assert!(h.iter().zip(&g).all(|(a, b)| a.to_bits() == b.to_bits()));
            }
            TRACK.with(|t| t.set(false));
            assert_eq!(CALLS.with(Cell::get), 0);
        }
    }
}

#[test]
fn fixed_data_folding_keeps_dynamic_inactive_inputs_and_preserves_jets() {
    use axiomad_v2::v4_bulk::OptimizationOptions;
    let ins = [active(Shape::Vector(3)), inactive(Shape::Scalar)];
    let ops = [
        Op::Constant(Shape::Vector(2), &[1., 2.]), // 2
        Op::MatVec {
            input: 2,
            rows: 3,
            matrix: &[1., 2., 3., 4., 5., 6.],
        }, // 3
        Op::Constant(Shape::Vector(3), &[1., 2., 3.]), // 4
        Op::Sub(3, 4),                             // 5 fixed
        Op::Mul(5, 5),                             // 6 fixed
        Op::Sum(6),                                // 7 fixed
        Op::NegHalfSquaredNorm(5),                 // 8 fixed
        Op::Add(7, 8),                             // 9 fixed
        Op::Scale(9, 0),                           // 10 active
        Op::Scale(1, 10),                          // 11 inactive input is dynamic
        Op::Sum(11),                               // 12
    ];
    let baseline = Plan::prepare(&ins, &ops, 12, true).unwrap();
    let (folded, report) =
        Plan::prepare_optimized(&ins, &ops, 12, true, OptimizationOptions::default()).unwrap();
    assert_eq!(report.folded_fixed_ops, 6);
    assert_eq!(report.fixed_data_removed_registers, 7);
    assert!(!report.fixed_data_fell_back);
    assert_eq!(folded.stats().forward_ops, 4);
    let (mut a, mut b) = (baseline.mixed_workspace(), folded.mixed_workspace());
    let (mut c, mut d) = (baseline.workspace(), folded.workspace());
    for i in -10..10 {
        let x = [1.25, -2., f64::from(i), f64::from(i) / 3.];
        let dir = [1., -2., 0.25];
        let (v, g, h) = a.hvp(&x, &dir).unwrap();
        let (vv, gg, hh) = b.hvp(&x, &dir).unwrap();
        assert_eq!(v.to_bits(), vv.to_bits());
        assert_eq!(g, gg);
        assert_eq!(h, hh);
        let (v, g) = c.gradient(&x).unwrap();
        let (vv, gg) = d.gradient(&x).unwrap();
        assert_eq!(v.to_bits(), vv.to_bits());
        assert_eq!(g, gg);
    }
}

#[test]
fn fixed_data_folding_does_not_hide_eager_rejections() {
    use axiomad_v2::v4_bulk::OptimizationOptions;
    let ins = [active(Shape::Scalar)];
    // Valid dead constant computation can be dropped, but an overflowing
    // dead constant expression and a disconnected dynamic overflow cannot.
    let ops = [
        Op::Constant(Shape::Scalar, &[2.]),
        Op::Add(1, 1),
        Op::Constant(Shape::Scalar, &[f64::MAX]),
        Op::Mul(3, 3),
    ];
    let (p, r) =
        Plan::prepare_optimized(&ins, &ops, 0, true, OptimizationOptions::default()).unwrap();
    assert_eq!(r.folded_fixed_ops, 1);
    assert_eq!(r.fixed_data_removed_registers, 2);
    assert!(p.workspace().gradient(&[1.]).is_err());
    assert!(p.mixed_workspace().hvp(&[1.], &[1.]).is_err());
    let ops = [
        Op::Constant(Shape::Scalar, &[2.]),
        Op::Add(1, 1),
        Op::Mul(0, 0),
    ];
    let (p, r) =
        Plan::prepare_optimized(&ins, &ops, 0, true, OptimizationOptions::default()).unwrap();
    assert_eq!(r.folded_fixed_ops, 1);
    assert_eq!(r.fixed_data_removed_registers, 2);
    let mut w = p.workspace();
    assert!(w.gradient(&[f64::MAX]).is_err());
    assert_eq!(w.gradient(&[2.]).unwrap(), (2., &[1.][..]));
}

#[test]
fn constant_likelihoods_fold_for_every_family() {
    use axiomad_v2::v4_bulk::OptimizationOptions;
    let ins = [active(Shape::Scalar)];
    let matrix = [1., 2., -3., 4., 0.1, -0.2];
    for family in [
        Family::NormalLogScale,
        Family::BernoulliLogit,
        Family::PoissonLog,
    ] {
        let y = if family == Family::NormalLogScale {
            [-0.1, 1.3, 2.]
        } else {
            [0., 1., 0.]
        };
        let ops = [
            Op::Constant(Shape::Vector(2), &[0.4, -0.6]),
            Op::Constant(Shape::Scalar, &[0.2]),
            Op::Glm {
                family,
                input: 1,
                log_scale: (family == Family::NormalLogScale).then_some(2),
                rows: 3,
                matrix: &matrix,
                y: &y,
            },
            Op::Mul(0, 3),
        ];
        let p = Plan::prepare(&ins, &ops, 4, true).unwrap();
        let (q, r) =
            Plan::prepare_optimized(&ins, &ops, 4, true, OptimizationOptions::default()).unwrap();
        assert_eq!(r.folded_fixed_ops, 1);
        assert_eq!(q.stats().forward_ops, 2);
        let (mut a, mut b) = (p.mixed_workspace(), q.mixed_workspace());
        for x in [-2., 0., 1.] {
            let (v, g, h) = a.hvp(&[x], &[0.7]).unwrap();
            let (vv, gg, hh) = b.hvp(&[x], &[0.7]).unwrap();
            assert_eq!(v.to_bits(), vv.to_bits());
            assert_eq!(g, gg);
            assert_eq!(h, hh);
        }
    }
}

#[test]
fn grouped_discrete_glms_match_direct() {
    // Identical predictor rows with mixed binary responses or large counts.
    for family in [Family::BernoulliLogit, Family::PoissonLog] {
        let cols = 3;
        let rows = 97;
        let matrix = (0..rows)
            .flat_map(|i| [1., (i % 7) as f64 / 4., (i % 3) as f64 - 1.])
            .collect::<Vec<_>>();
        let y = (0..rows)
            .map(|i| {
                if family == Family::BernoulliLogit {
                    (i % 2) as f64
                } else {
                    (i % 13) as f64
                }
            })
            .collect::<Vec<_>>();
        let input = [active(Shape::Vector(cols))];
        let ops = [Op::Glm {
            family,
            input: 0,
            log_scale: None,
            rows,
            matrix: &matrix,
            y: &y,
        }];
        let p = Plan::prepare(&input, &ops, 1, true).unwrap();
        let (q, r) = Plan::prepare_grouped(&input, &ops, 1, true).unwrap();
        assert_eq!(r.len(), 1);
        assert_eq!(r[0].grouped_rows, 21);
        assert!(r[0].applied);
        assert!(q.constant_bytes() < p.constant_bytes());
        let (mut a, mut b) = (p.mixed_workspace(), q.mixed_workspace());
        let mut g = q.workspace();
        for i in 0..100 {
            let x = [i as f64 / 50. - 1., 0.3, -0.5];
            let d = [0.2, 0.3, 1.];
            let (v, ga, ha) = a.hvp(&x, &d).unwrap();
            let (w, gb, hb) = b.hvp(&x, &d).unwrap();
            close(v, w);
            let (wg, gg) = g.gradient(&x).unwrap();
            assert_eq!(w.to_bits(), wg.to_bits());
            for j in 0..cols {
                close(ga[j], gb[j]);
                close(ha[j], hb[j]);
                assert_eq!(gb[j].to_bits(), gg[j].to_bits());
            }
        }
        CALLS.with(|c| c.set(0));
        TRACK.with(|t| t.set(true));
        for _ in 0..8 {
            std::hint::black_box(g.gradient(&[0.2, 0.3, 0.4]).unwrap());
            std::hint::black_box(b.hvp(&[0.2, 0.3, 0.4], &[1., 2., 3.]).unwrap());
        }
        TRACK.with(|t| t.set(false));
        assert_eq!(CALLS.with(Cell::get), 0);
        assert!(g.gradient(&[f64::INFINITY, 0., 0.]).is_err());
        assert!(b.hvp(&[0., 0., 0.], &[f64::NAN, 0., 0.]).is_err());
        assert!(g.gradient(&[0., 0., 0.]).is_ok());
    }
}

#[test]
fn grouping_admission_counts_and_signed_zero_keys() {
    let input = [active(Shape::Vector(1))];
    let matrix = [0., -0., 0., -0., 0., -0.];
    let y = [f64::from(i32::MAX); 6];
    let op = Op::Glm {
        family: Family::PoissonLog,
        input: 0,
        log_scale: None,
        rows: 6,
        matrix: &matrix,
        y: &y,
    };
    let (p, r) = Plan::prepare_grouped(&input, &[op], 1, true).unwrap();
    assert_eq!(r[0].grouped_rows, 2);
    assert!(r[0].applied);
    let mut m = p.mixed_workspace();
    let (v, g, h) = m.hvp(&[1.], &[1.]).unwrap();
    assert_eq!(v, -6.);
    assert_eq!(g, &[0.]);
    assert_eq!(h, &[0.]);
    let m = [1., 2., 3.];
    let ys = [0., 1., 0.];
    let op = Op::Glm {
        family: Family::BernoulliLogit,
        input: 0,
        log_scale: None,
        rows: 3,
        matrix: &m,
        y: &ys,
    };
    let (_, r) = Plan::prepare_grouped(&input, &[op], 1, true).unwrap();
    assert!(!r[0].applied);
    let ys = [0., 2., 0.];
    let invalid = Op::Glm {
        family: Family::BernoulliLogit,
        input: 0,
        log_scale: None,
        rows: 3,
        matrix: &m,
        y: &ys,
    };
    assert!(Plan::prepare_grouped(&input, &[invalid], 1, true).is_err());
}

#[test]
fn polynomial_logit_matches_reference_and_preserves_fallback() {
    use axiomad_v2::v4_bulk::{LogitKernel, SimdBackend};
    for backend in [SimdBackend::Avx2, SimdBackend::Avx512]
        .into_iter()
        .filter(|b| b.available())
    {
        let rows = if backend == SimdBackend::Avx2 { 4 } else { 8 };
        let matrix = vec![1.; rows];
        for yi in [0., 1.] {
            let y = vec![yi; rows];
            let p = Plan::prepare(
                &[active(Shape::Vector(1))],
                &[Op::Glm {
                    family: Family::BernoulliLogit,
                    input: 0,
                    log_scale: None,
                    rows,
                    matrix: &matrix,
                    y: &y,
                }],
                1,
                true,
            )
            .unwrap();
            let mut reference = p.mixed_workspace();
            let mut mixed = p
                .mixed_workspace_with_logit_kernel(backend, LogitKernel::ExperimentalPolynomial)
                .unwrap();
            let mut primal = p
                .workspace_with_logit_kernel(backend, LogitKernel::ExperimentalPolynomial)
                .unwrap();
            let mut points = vec![
                -1000., -745., -513., -512., -20., -0., 0., 20., 512., 513., 745., 1000.,
            ];
            // Sample the full range and both sides of reduction boundaries.
            for k in 0..=738 {
                let a = (k as f64 + 0.5) * std::f64::consts::LN_2;
                for z in [a, a - 1e-12, a + 1e-12] {
                    points.extend([z, -z]);
                }
            }
            for x in points {
                let (v, g, h) = reference.hvp(&[x], &[1.]).unwrap();
                let (w, gg, hh) = mixed.hvp(&[x], &[1.]).unwrap();
                let (pval, pg) = primal.gradient(&[x]).unwrap();
                assert_eq!(w.to_bits(), pval.to_bits());
                assert_eq!(gg[0].to_bits(), pg[0].to_bits());
                for (a, b) in [(v, w), (g[0], gg[0]), (h[0], hh[0])] {
                    if x.abs() > 512. {
                        assert_eq!(a.to_bits(), b.to_bits());
                    } else {
                        assert!(
                            (a - b).abs() <= 8e-15 * a.abs().max(b.abs()) + f64::from_bits(1),
                            "{backend:?} {x} {a} {b}"
                        );
                    }
                }
            }
            assert!(primal.gradient(&[f64::NAN]).is_err());
            assert!(mixed.hvp(&[0.], &[f64::INFINITY]).is_err());
            assert!(mixed.hvp(&[1.], &[1.]).is_ok());
        }
        // Independent predictors and a partial packet: check lane order,
        // both label signs, and the original scalar tail.
        let cols = rows;
        let n = rows + 1;
        let matrix = (0..n)
            .flat_map(|i| (0..cols).map(move |j| f64::from(i % cols == j)))
            .collect::<Vec<_>>();
        let y = (0..n).map(|i| (i % 2) as f64).collect::<Vec<_>>();
        let p = Plan::prepare(
            &[active(Shape::Vector(cols))],
            &[Op::Glm {
                family: Family::BernoulliLogit,
                input: 0,
                log_scale: None,
                rows: n,
                matrix: &matrix,
                y: &y,
            }],
            1,
            true,
        )
        .unwrap();
        let mut a = p.mixed_workspace();
        let mut b = p
            .mixed_workspace_with_logit_kernel(backend, LogitKernel::ExperimentalPolynomial)
            .unwrap();
        for i in 0..40 {
            let x = (0..cols)
                .map(|j| (j as f64 - 2.) * (i as f64 - 20.))
                .collect::<Vec<_>>();
            let d = (0..cols).map(|j| j as f64 * 0.1 - 1.).collect::<Vec<_>>();
            let (v, g, h) = a.hvp(&x, &d).unwrap();
            let (w, gg, hh) = b.hvp(&x, &d).unwrap();
            close(v, w);
            for j in 0..cols {
                close(g[j], gg[j]);
                close(h[j], hh[j]);
            }
        }
    }
}

#[test]
fn blocked_logit_layout_and_reduction() {
    use axiomad_v2::v4_bulk::{LogitKernel, SimdBackend};
    let mut cases = 0;
    for cols in [1, 2, 3, 4, 5, 8, 9] {
        for rows in [1, 3, 7, 8, 9, 12, 15, 16, 17, 33, 101] {
            let matrix = (0..rows * cols)
                .map(|i| ((i * 13 + i / cols * 7) % 101) as f64 / 51. - 1.)
                .collect::<Vec<_>>();
            let y = (0..rows)
                .map(|i| (i % 3 == 0) as u8 as f64)
                .collect::<Vec<_>>();
            let inputs = [active(Shape::Vector(cols)), active(Shape::Scalar)];
            let ops = [
                Op::Glm {
                    family: Family::BernoulliLogit,
                    input: 0,
                    log_scale: None,
                    rows,
                    matrix: &matrix,
                    y: &y,
                },
                Op::Scale(1, 2),
                Op::Add(2, 3),
            ];
            let a = Plan::prepare(&inputs, &ops, 4, true).unwrap();
            let b = Plan::prepare(&inputs, &ops, 4, true)
                .unwrap()
                .with_blocked_logit()
                .with_blocked_logit();
            assert_eq!(a.constant_bytes(), b.constant_bytes());
            let mut reference = a.mixed_workspace();
            let mut packed_scalar = b.mixed_workspace();
            for k in 0..12 {
                let mut x = (0..cols)
                    .map(|j| ((k * 31 + j * 19) % 37) as f64 / 18. - 1.)
                    .collect::<Vec<_>>();
                // Force out-of-range packets but retain many finite predictors.
                if k == 11 {
                    x[0] = 1000.;
                }
                x.push(-0.2);
                let d = (0..=cols).map(|j| (j as f64 - 2.) / 3.).collect::<Vec<_>>();
                let (v, g, h) = reference.hvp(&x, &d).unwrap();
                let (pv, pg, ph) = packed_scalar.hvp(&x, &d).unwrap();
                assert_eq!(v.to_bits(), pv.to_bits());
                for (&a, &b) in g.iter().chain(h).zip(pg.iter().chain(ph)) {
                    assert_eq!(a.to_bits(), b.to_bits());
                }
                for backend in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512]
                    .into_iter()
                    .filter(|b| b.available())
                {
                    let mut m = b
                        .mixed_workspace_with_logit_kernel(
                            backend,
                            LogitKernel::ExperimentalPolynomial,
                        )
                        .unwrap();
                    let mut w = b
                        .workspace_with_logit_kernel(backend, LogitKernel::ExperimentalPolynomial)
                        .unwrap();
                    let (bv, bg, bh) = m.hvp(&x, &d).unwrap();
                    let (wv, wg) = w.gradient(&x).unwrap();
                    close(v, bv);
                    close(bv, wv);
                    for ((&a, &b), &c) in g.iter().zip(bg).zip(wg) {
                        close(a, b);
                        close(b, c);
                    }
                    for (&a, &b) in h.iter().zip(bh) {
                        close(a, b);
                    }
                    cases += 1;
                }
            }
        }
    }
    assert!(cases >= 924);
}

#[test]
fn blocked_logit_rejection_and_no_allocations() {
    use axiomad_v2::v4_bulk::{LogitKernel, SimdBackend};
    let matrix = [2.; 16];
    let y = [1.; 16];
    let p = Plan::prepare(
        &[active(Shape::Vector(1))],
        &[Op::Glm {
            family: Family::BernoulliLogit,
            input: 0,
            log_scale: None,
            rows: 16,
            matrix: &matrix,
            y: &y,
        }],
        1,
        true,
    )
    .unwrap()
    .with_blocked_logit();
    for backend in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512]
        .into_iter()
        .filter(|b| b.available())
    {
        let mut w = p
            .workspace_with_logit_kernel(backend, LogitKernel::ExperimentalPolynomial)
            .unwrap();
        let mut m = p
            .mixed_workspace_with_logit_kernel(backend, LogitKernel::ExperimentalPolynomial)
            .unwrap();
        assert!(w.gradient(&[f64::MAX]).is_err());
        assert!(m.hvp(&[1.], &[f64::MAX]).is_err());
        assert!(w.gradient(&[f64::NAN]).is_err());
        CALLS.with(|c| c.set(0));
        TRACK.with(|t| t.set(true));
        for x in [-1000., -256., -0., 0., 256., 1000.] {
            std::hint::black_box(w.gradient(&[x]).unwrap());
            std::hint::black_box(m.hvp(&[x], &[1.]).unwrap());
        }
        TRACK.with(|t| t.set(false));
        assert_eq!(CALLS.with(Cell::get), 0);
    }
}

#[test]
fn blocked_logit_inactive_and_grouped_unchanged() {
    let matrix = [1.; 32];
    let y = [1.; 16];
    let op = Op::Glm {
        family: Family::BernoulliLogit,
        input: 0,
        log_scale: None,
        rows: 16,
        matrix: &matrix,
        y: &y,
    };
    let inputs = [inactive(Shape::Vector(2))];
    let p = Plan::prepare(&inputs, &[op], 1, true).unwrap();
    let q = Plan::prepare(&inputs, &[op], 1, true)
        .unwrap()
        .with_blocked_logit();
    assert_eq!(
        p.workspace().gradient(&[0.3, -0.2]).unwrap(),
        q.workspace().gradient(&[0.3, -0.2]).unwrap()
    );
    let inputs = [active(Shape::Vector(2))];
    let (p, r) = Plan::prepare_grouped(&inputs, &[op], 1, true).unwrap();
    assert!(r[0].applied);
    let (q, _) = Plan::prepare_grouped(&inputs, &[op], 1, true).unwrap();
    let q = q.with_blocked_logit();
    assert_eq!(
        p.workspace().gradient(&[0.3, -0.2]).unwrap(),
        q.workspace().gradient(&[0.3, -0.2]).unwrap()
    );
}

#[test]
fn compact_storage_admission() {
    use axiomad_v2::v4_bulk::StoragePolicy;
    let input = [active(Shape::Scalar)];
    let make = |c: f64| {
        Plan::prepare(
            &input,
            &[Op::Constant(Shape::Scalar, &[c]), Op::Add(0, 1)],
            2,
            true,
        )
        .unwrap()
    };
    assert!(make(0.1).into_float32(StoragePolicy::Exact).is_err());
    assert!(make(f64::MAX).into_float32(StoragePolicy::Round).is_err());
    let plan = make(f64::from_bits(1))
        .into_float32(StoragePolicy::Round)
        .unwrap();
    let r = plan.storage_report();
    assert_eq!(
        (r.elements, r.changed_elements, r.nonzero_to_zero),
        (1, 1, 1)
    );
    assert_eq!(r.max_absolute_change.to_bits(), 1);
    let plan = make(-0.).into_float32(StoragePolicy::Exact).unwrap();
    assert_eq!(plan.storage_report().changed_elements, 0);
    assert!(make(1.)
        .with_blocked_logit()
        .into_float32(StoragePolicy::Exact)
        .is_err());
    // Counts cannot silently be rounded, even in the opt-in approximate mode.
    let input = [active(Shape::Vector(1))];
    let make = |y: &[f64]| {
        let matrix = vec![1.; y.len()];
        Plan::prepare(
            &input,
            &[Op::Glm {
                family: Family::PoissonLog,
                input: 0,
                log_scale: None,
                rows: y.len(),
                matrix: &matrix,
                y,
            }],
            1,
            true,
        )
        .unwrap()
    };
    assert!(make(&[16_777_217.])
        .into_float32(StoragePolicy::Round)
        .is_err());
    assert!(make(&[16_777_216.])
        .into_float32(StoragePolicy::Exact)
        .is_ok());
    let y = [16_777_216., 1.];
    let (plan, r) = Plan::prepare_grouped(
        &input,
        &[Op::Glm {
            family: Family::PoissonLog,
            input: 0,
            log_scale: None,
            rows: 2,
            matrix: &[1., 1.],
            y: &y,
        }],
        1,
        true,
    )
    .unwrap();
    assert!(r[0].applied);
    assert!(plan.into_float32(StoragePolicy::Round).is_err());
}

#[test]
fn compact_precision_glm_composition_and_mixed() {
    use axiomad_v2::v4_bulk::{SimdBackend, StoragePolicy};
    // Reference uses precisely the same quantized data as both compact modes.
    for family in [
        Family::NormalLogScale,
        Family::BernoulliLogit,
        Family::PoissonLog,
    ] {
        for cols in [1, 2, 3, 4, 5, 8, 9] {
            let rows = 37;
            let x = (0..cols * rows)
                .map(|i| (i % 37) as f64 / 31. - 0.5)
                .collect::<Vec<_>>();
            let y = (0..rows)
                .map(|i| match family {
                    Family::NormalLogScale => (i % 7) as f64 / 5.,
                    Family::BernoulliLogit => (i % 2) as f64,
                    Family::PoissonLog => (i % 5) as f64,
                })
                .collect::<Vec<_>>();
            let xq = x.iter().map(|&v| f64::from(v as f32)).collect::<Vec<_>>();
            let yq = y.iter().map(|&v| f64::from(v as f32)).collect::<Vec<_>>();
            let ins = [
                active(Shape::Vector(cols)),
                active(Shape::Scalar),
                inactive(Shape::Scalar),
            ];
            let make = |x: &[f64], y: &[f64]| {
                Plan::prepare(
                    &ins,
                    &[
                        Op::Glm {
                            family,
                            input: 0,
                            log_scale: (family == Family::NormalLogScale).then_some(1),
                            rows,
                            matrix: x,
                            y,
                        },
                        Op::Scale(2, 3),
                        Op::Mul(3, 3),
                        Op::Add(4, 5),
                    ],
                    6,
                    true,
                )
                .unwrap()
            };
            let reference = make(&xq, &yq);
            let compact = make(&x, &y).into_float32(StoragePolicy::Round).unwrap();
            assert_eq!(compact.constant_bytes() * 2, reference.constant_bytes());
            let mut r = reference.mixed_workspace();
            let mut c = compact.mixed64();
            let mut f = compact.mixed32();
            let mut g = compact.workspace32(SimdBackend::Scalar).unwrap();
            assert_eq!(c.buffer_bytes(), 2 * f.buffer_bytes());
            for i in 0..24 {
                let mut v = (0..cols)
                    .map(|j| f64::from(((i * 7 + j * 3) % 23) as f32 / 32. - 0.3))
                    .collect::<Vec<_>>();
                v.extend([0.125, -0.25]);
                let d = (0..=cols)
                    .map(|j| f64::from(j as f32 / 32. - 0.25))
                    .collect::<Vec<_>>();
                let (rv, rg, rh) = r.hvp(&v, &d).unwrap();
                let (cv, cg, ch) = c.hvp(&v, &d).unwrap();
                assert_eq!(rv.to_bits(), cv.to_bits());
                for (&a, &b) in rg.iter().chain(rh).zip(cg.iter().chain(ch)) {
                    assert_eq!(a.to_bits(), b.to_bits());
                }
                let (fv, fg, fh) = f.hvp(&v, &d).unwrap();
                let (gv, gg) = g.gradient(&v).unwrap();
                assert_eq!(fv.to_bits(), gv.to_bits());
                assert!(fg.iter().zip(gg).all(|(a, b)| a.to_bits() == b.to_bits()));
                for (a, b) in [(rv, fv)].into_iter().chain(
                    rg.iter()
                        .chain(rh)
                        .copied()
                        .zip(fg.iter().chain(fh).copied()),
                ) {
                    assert!(
                        (a - f64::from(b)).abs() <= 2e-5 * (1. + a.abs()),
                        "{family:?} {cols} {a} {b}"
                    );
                }
            }
        }
    }
}

#[test]
fn compact_vector_simd_reuse_and_rejection() {
    use axiomad_v2::v4_bulk::{SimdBackend, StoragePolicy};
    for n in [1, 17, 31, 32, 63, 64, 65, 257] {
        let c = vec![0.125; n];
        let p = Plan::prepare(
            &[
                active(Shape::Vector(n)),
                active(Shape::Scalar),
                inactive(Shape::Scalar),
            ],
            &[
                Op::Constant(Shape::Vector(n), &c),
                Op::Add(0, 3),
                Op::Sub(4, 0),
                Op::Mul(4, 5),
                Op::Scale(1, 6),
                Op::NegHalfSquaredNorm(7),
                Op::Sum(4),
                Op::Add(8, 9),
            ],
            10,
            true,
        )
        .unwrap()
        .into_float32(StoragePolicy::Exact)
        .unwrap();
        let mut r = p.workspace32(SimdBackend::Scalar).unwrap();
        let mut x = (0..n)
            .map(|i| (i % 17) as f64 / 16. - 0.5)
            .collect::<Vec<_>>();
        x.extend([0.25, 1.]);
        let (rv, rg) = r.gradient(&x).unwrap();
        let mut mix = p.mixed32();
        let d = vec![0.125; n + 1];
        assert!(mix.hvp(&x, &d).is_ok());
        for b in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512]
            .into_iter()
            .filter(|b| b.available())
        {
            let mut w = p.workspace32(b).unwrap();
            let mut w64 = p.workspace64(b).unwrap();
            let (v, g) = w.gradient(&x).unwrap();
            assert_eq!(rv.to_bits(), v.to_bits());
            assert!(rg.iter().zip(g).all(|(a, b)| a.to_bits() == b.to_bits()));
            let bad = x.len() - 1; // Even an unused inactive input must survive conversion.
            let old = x[bad];
            x[bad] = f64::MAX;
            assert!(w.gradient(&x).is_err());
            assert!(mix.hvp(&x, &d).is_err());
            x[bad] = old;
            CALLS.with(|c| c.set(0));
            TRACK.with(|t| t.set(true));
            for _ in 0..10 {
                std::hint::black_box(w.gradient(&x).unwrap());
                std::hint::black_box(w64.gradient(&x).unwrap());
                std::hint::black_box(mix.hvp(&x, &d).unwrap());
            }
            TRACK.with(|t| t.set(false));
            assert_eq!(CALLS.with(Cell::get), 0);
        }
    }
}

#[test]
fn blocked_normal_poisson_layout_and_mixed() {
    use axiomad_v2::v4_bulk::{LogitKernel, SimdBackend, StoragePolicy};
    for family in [None, Some(Family::NormalLogScale), Some(Family::PoissonLog)] {
        for cols in [1, 2, 3, 4, 5, 8, 9] {
            for rows in [1, 7, 8, 9, 15, 16, 17, 33, 101] {
                let matrix = (0..rows * cols)
                    .map(|i| ((i * 13 + i / cols * 7) % 101) as f64 / 51. - 1.)
                    .collect::<Vec<_>>();
                let y = (0..rows)
                    .map(|i| {
                        if family == Some(Family::PoissonLog) {
                            (i % 7) as f64
                        } else {
                            (i % 13) as f64 / 7. - 1.
                        }
                    })
                    .collect::<Vec<_>>();
                let op = if let Some(family) = family {
                    Op::Glm {
                        family,
                        input: 0,
                        log_scale: (family == Family::NormalLogScale).then_some(1),
                        rows,
                        matrix: &matrix,
                        y: &y,
                    }
                } else {
                    Op::FixedNormal {
                        input: 0,
                        rows,
                        matrix: &matrix,
                        y: &y,
                    }
                };
                let ins = [active(Shape::Vector(cols)), active(Shape::Scalar)];
                let ops = [op, Op::Scale(1, 2), Op::Add(2, 3)];
                let a = Plan::prepare(&ins, &ops, 4, true).unwrap();
                let make = || {
                    Plan::prepare(&ins, &ops, 4, true)
                        .unwrap()
                        .with_blocked_glm()
                        .with_blocked_glm()
                };
                let b = make();
                assert_eq!(a.constant_bytes(), b.constant_bytes());
                assert!(make().into_float32(StoragePolicy::Round).is_err());
                let mut reference = a.mixed_workspace();
                for backend in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512]
                    .into_iter()
                    .filter(|b| b.available())
                {
                    let mut w = b.workspace_with_backend(backend).unwrap();
                    let mut m = b
                        .mixed_workspace_with_logit_kernel(backend, LogitKernel::Reference)
                        .unwrap();
                    for k in 0..12 {
                        let mut x = (0..cols)
                            .map(|j| ((k * 31 + j * 19) % 37) as f64 / 36. - 0.5)
                            .collect::<Vec<_>>();
                        x.push(-0.2);
                        let d = (0..=cols).map(|j| (j as f64 - 2.) / 3.).collect::<Vec<_>>();
                        let (v, g, h) = reference.hvp(&x, &d).unwrap();
                        let (bv, bg, bh) = m.hvp(&x, &d).unwrap();
                        let (wv, wg) = w.gradient(&x).unwrap();
                        close(v, bv);
                        close(bv, wv);
                        for ((&a, &b), &c) in g.iter().zip(bg).zip(wg) {
                            close(a, b);
                            close(b, c);
                        }
                        for (&a, &b) in h.iter().zip(bh) {
                            close(a, b);
                        }
                    }
                    let mut bad = vec![f64::INFINITY; cols + 1];
                    assert!(w.gradient(&bad).is_err());
                    bad.fill(0.125);
                    let mut d = vec![f64::NAN; cols + 1];
                    assert!(m.hvp(&bad, &d).is_err());
                    d.fill(0.125);
                    CALLS.with(|c| c.set(0));
                    TRACK.with(|t| t.set(true));
                    std::hint::black_box(w.gradient(&bad).unwrap());
                    std::hint::black_box(m.hvp(&bad, &d).unwrap());
                    TRACK.with(|t| t.set(false));
                    assert_eq!(CALLS.with(Cell::get), 0);
                }
            }
        }
    }
}

#[test]
fn half_storage_and_lossless_automatic_selection() {
    use axiomad_v2::v4_bulk::{BFloat16, Binary16, ExactStoragePlan, SimdBackend, StoragePolicy};
    let input = [active(Shape::Scalar)];
    let make = |c: f64| {
        Plan::prepare(
            &input,
            &[Op::Constant(Shape::Scalar, &[c]), Op::Add(0, 1)],
            2,
            true,
        )
        .unwrap()
    };
    assert!(matches!(
        make(-0.).into_smallest_exact().unwrap(),
        ExactStoragePlan::Binary16(_)
    ));
    assert!(matches!(
        make(1_048_576.).into_smallest_exact().unwrap(),
        ExactStoragePlan::BFloat16(_)
    ));
    assert!(matches!(
        make(1.000_000_119_209_289_6).into_smallest_exact().unwrap(),
        ExactStoragePlan::Float32(_)
    ));
    assert!(matches!(
        make(0.1).into_smallest_exact().unwrap(),
        ExactStoragePlan::Float64(_)
    ));
    assert!(make(65520.).into_float16(StoragePolicy::Round).is_err());
    assert!(make(f64::MAX).into_bfloat16(StoragePolicy::Round).is_err());
    assert!(make(0.1).into_float16(StoragePolicy::Exact).is_err());
    let h = make(0.1).into_float16(StoragePolicy::Round).unwrap();
    assert_eq!(h.constant_bytes(), 2);
    assert_eq!(h.storage_report().changed_elements, 1);
    let q = Binary16::from_f64(0.1).unwrap().to_f64();
    assert_eq!(
        h.workspace64(SimdBackend::Scalar)
            .unwrap()
            .gradient(&[0.])
            .unwrap()
            .0
            .to_bits(),
        q.to_bits()
    );
    let b = make(0.1).into_bfloat16(StoragePolicy::Round).unwrap();
    let q = BFloat16::from_f64(0.1).unwrap().to_f64();
    assert_eq!(
        b.workspace64(SimdBackend::Scalar)
            .unwrap()
            .gradient(&[0.])
            .unwrap()
            .0
            .to_bits(),
        q.to_bits()
    );
    let b = make(-f64::from_bits(1))
        .into_bfloat16(StoragePolicy::Round)
        .unwrap();
    assert_eq!(b.storage_report().nonzero_to_zero, 1);
    let make_counts = |y: f64| {
        Plan::prepare(
            &[active(Shape::Vector(1))],
            &[Op::Glm {
                family: Family::PoissonLog,
                input: 0,
                log_scale: None,
                rows: 1,
                matrix: &[1.],
                y: &[y],
            }],
            1,
            true,
        )
        .unwrap()
    };
    assert!(make_counts(2049.)
        .into_float16(StoragePolicy::Round)
        .is_err());
    assert!(make_counts(257.)
        .into_bfloat16(StoragePolicy::Round)
        .is_err());
    let (plan, _) = Plan::prepare_grouped(
        &[active(Shape::Vector(1))],
        &[Op::Glm {
            family: Family::PoissonLog,
            input: 0,
            log_scale: None,
            rows: 2,
            matrix: &[1., 1.],
            y: &[2048., 1.],
        }],
        1,
        true,
    )
    .unwrap();
    assert!(plan.into_float16(StoragePolicy::Round).is_err());
}

#[test]
fn compact_blocked_likelihoods_and_hvps() {
    use axiomad_v2::v4_bulk::{CompactPlan, FixedData, SimdBackend, StoragePolicy};
    // Exact dyadic inputs fit all three compact storage formats. Compare
    // against row-major f64, including active scale and downstream products.
    fn exercise<D: FixedData>(a: &Plan, compact: CompactPlan<D>, cols: usize) {
        let b = compact
            .with_blocked_glm()
            .with_blocked_logit()
            .with_blocked_glm()
            .with_blocked_logit();
        assert_eq!(b.storage_report().changed_elements, 0);
        let mut r = a.mixed_workspace();
        let d = (0..=cols).map(|j| (j as f64 - 2.) / 8.).collect::<Vec<_>>();
        for backend in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512]
            .into_iter()
            .filter(|b| b.available())
        {
            let mut w = b.workspace64(backend).unwrap();
            let mut m = b.mixed64_with_backend(backend).unwrap();
            let mut w32 = b.workspace32(backend).unwrap();
            let mut m32 = b.mixed32_with_backend(backend).unwrap();
            for k in 0..5 {
                let mut x = (0..cols)
                    .map(|j| ((k * 31 + j * 19) % 37) as f64 / 32. - 0.5)
                    .collect::<Vec<_>>();
                x.push(-0.25);
                let (v, g, h) = r.hvp(&x, &d).unwrap();
                let (mv, mg, mh) = m.hvp(&x, &d).unwrap();
                let (wv, wg) = w.gradient(&x).unwrap();
                close(v, mv);
                close(v, wv);
                for ((&a, &b), &c) in g.iter().zip(mg).zip(wg) {
                    close(a, b);
                    close(a, c);
                }
                for (&a, &b) in h.iter().zip(mh) {
                    close(a, b);
                }
                let (mv, mg, mh) = m32.hvp(&x, &d).unwrap();
                let (wv, wg) = w32.gradient(&x).unwrap();
                let c32 = |a: f64, b: f32| {
                    assert!(
                        (a - f64::from(b)).abs() <= 2e-5 * (1. + a.abs()),
                        "{a} != {b}"
                    )
                };
                c32(v, mv);
                c32(v, wv);
                for ((&a, &b), &c) in g.iter().zip(mg).zip(wg) {
                    c32(a, b);
                    c32(a, c);
                }
                for (&a, &b) in h.iter().zip(mh) {
                    c32(a, b);
                }
            }
            let mut x = vec![f64::NAN; cols + 1];
            assert!(w.gradient(&x).is_err());
            assert!(w32.gradient(&x).is_err());
            x.fill(0.125);
            let bad = vec![f64::MAX; cols + 1];
            assert!(m32.hvp(&x, &bad).is_err());
            CALLS.with(|c| c.set(0));
            TRACK.with(|t| t.set(true));
            std::hint::black_box(w.gradient(&x).unwrap());
            std::hint::black_box(m.hvp(&x, &d).unwrap());
            std::hint::black_box(w32.gradient(&x).unwrap());
            std::hint::black_box(m32.hvp(&x, &d).unwrap());
            TRACK.with(|t| t.set(false));
            assert_eq!(CALLS.with(Cell::get), 0);
        }
    }
    for family in [
        None,
        Some(Family::NormalLogScale),
        Some(Family::BernoulliLogit),
        Some(Family::PoissonLog),
    ] {
        for cols in [1, 2, 3, 4, 5, 8, 9] {
            for rows in [1, 7, 8, 9, 17, 33, 101] {
                let matrix = (0..rows * cols)
                    .map(|i| ((i * 13 + i / cols * 7) % 101) as f64 / 64. - 0.5)
                    .collect::<Vec<_>>();
                let y = (0..rows)
                    .map(|i| match family {
                        Some(Family::BernoulliLogit) => (i % 2) as f64,
                        Some(Family::PoissonLog) => (i % 7) as f64,
                        _ => (i % 13) as f64 / 8. - 1.,
                    })
                    .collect::<Vec<_>>();
                let op = if let Some(family) = family {
                    Op::Glm {
                        family,
                        input: 0,
                        log_scale: (family == Family::NormalLogScale).then_some(1),
                        rows,
                        matrix: &matrix,
                        y: &y,
                    }
                } else {
                    Op::FixedNormal {
                        input: 0,
                        rows,
                        matrix: &matrix,
                        y: &y,
                    }
                };
                let ins = [active(Shape::Vector(cols)), active(Shape::Scalar)];
                let ops = [op, Op::Scale(1, 2), Op::Add(2, 3)];
                let make = || Plan::prepare(&ins, &ops, 4, true).unwrap();
                let a = make();
                exercise(&a, make().into_float32(StoragePolicy::Exact).unwrap(), cols);
                exercise(&a, make().into_float16(StoragePolicy::Exact).unwrap(), cols);
                exercise(
                    &a,
                    make().into_bfloat16(StoragePolicy::Exact).unwrap(),
                    cols,
                );
            }
        }
    }
}

#[test]
fn compact_wide_accumulation_preserves_small_terms() {
    use axiomad_v2::v4_bulk::{SimdBackend, StoragePolicy};
    if !SimdBackend::Avx2.available() {
        return;
    }
    let rows = 100_003;
    let matrix = vec![1.; rows];
    let mut y = vec![1.; rows];
    y[0] = 10000.;
    let make = || {
        Plan::prepare(
            &[active(Shape::Vector(1))],
            &[Op::FixedNormal {
                input: 0,
                rows,
                matrix: &matrix,
                y: &y,
            }],
            1,
            true,
        )
        .unwrap()
    };
    let p = make();
    let direct = make().into_float32(StoragePolicy::Exact).unwrap();
    let wide = make()
        .into_float32(StoragePolicy::Exact)
        .unwrap()
        .with_blocked_glm();
    let exact = p
        .workspace_with_backend(SimdBackend::Scalar)
        .unwrap()
        .gradient(&[0.])
        .unwrap()
        .0;
    let ordinary = direct
        .workspace32(SimdBackend::Scalar)
        .unwrap()
        .gradient(&[0.])
        .unwrap()
        .0;
    let wide_value = wide
        .workspace32(SimdBackend::Avx2)
        .unwrap()
        .gradient(&[0.])
        .unwrap()
        .0;
    assert_eq!(wide_value, exact as f32);
    assert!((exact - f64::from(wide_value)).abs() < (exact - f64::from(ordinary)).abs());
}

#[test]
fn fixed_density_composes_with_reverse_seeds_and_precision_rejection() {
    use axiomad_v2::v4_bulk::{SimdBackend, StoragePolicy};
    use axiomad_v2::v4_probability::{Coordinates, Density, PreparedDensity};
    let density = PreparedDensity::prepare(Density::BetaShapes, &[0.2, 0.5, 0.8]).unwrap();
    let inputs = [active(Shape::Vector(2)), active(Shape::Scalar)];
    let ops = [
        Op::FixedDensity {
            input: 0,
            density,
            coordinates: Coordinates::LogWithJacobian,
        },
        Op::Scale(1, 2),
        Op::Mul(3, 3),
    ];
    let p = Plan::prepare(&inputs, &ops, 4, true).unwrap();
    assert!(Plan::prepare(&[active(Shape::Scalar)], &ops[..1], 1, true).is_err());
    let mut m = p.mixed_workspace();
    let mut w = p.workspace();
    let x = [0.2, -0.1, 0.8];
    let d = [0.3, -0.4, 0.5];
    let e = density
        .evaluate([x[0], x[1]], Coordinates::LogWithJacobian)
        .unwrap();
    let z = e.value * x[2];
    let dz = x[2] * (e.gradient[0] * d[0] + e.gradient[1] * d[1]) + d[2] * e.value;
    let h = e.hvp([d[0], d[1]]).unwrap();
    let gz = [x[2] * e.gradient[0], x[2] * e.gradient[1], e.value];
    let hz = [
        x[2] * h[0] + d[2] * e.gradient[0],
        x[2] * h[1] + d[2] * e.gradient[1],
        e.gradient[0] * d[0] + e.gradient[1] * d[1],
    ];
    let (v, g, hv) = m.hvp(&x, &d).unwrap();
    close(v, z * z);
    for i in 0..3 {
        close(g[i], 2. * z * gz[i]);
        close(hv[i], 2. * dz * gz[i] + 2. * z * hz[i]);
    }
    let expected = (v, g.to_vec(), hv.to_vec());
    CALLS.with(|c| c.set(0));
    TRACK.with(|t| t.set(true));
    for _ in 0..16 {
        assert!(m.hvp(&[1000., 0., 1.], &d).is_err());
        let (v, g, h) = m.hvp(&x, &d).unwrap();
        assert_eq!(
            (v, g, h),
            (expected.0, expected.1.as_slice(), expected.2.as_slice())
        );
        assert_eq!(w.gradient(&x).unwrap(), (expected.0, expected.1.as_slice()));
    }
    TRACK.with(|t| t.set(false));
    assert_eq!(CALLS.with(Cell::get), 0);
    let compact = p.into_float32(StoragePolicy::Exact).unwrap();
    assert!(compact
        .workspace32(SimdBackend::Scalar)
        .unwrap()
        .gradient(&x)
        .is_err());
    assert!(compact.mixed32().hvp(&x, &d).is_err());
    let mut cm = compact.mixed64();
    assert_eq!(
        cm.hvp(&x, &d).unwrap(),
        (expected.0, expected.1.as_slice(), expected.2.as_slice())
    );
}

#[test]
fn automatic_approximate_storage_selection_keeps_counts_exact() {
    use axiomad_v2::v4_bulk::{StoragePlan, StorageTolerance};
    let t = StorageTolerance {
        absolute: 0.,
        relative: 1e-3,
    };
    assert!(t.admits(0.1, f64::from(0.1f32)));
    assert!(!t.admits(0., -0.));
    assert!(!t.admits(1., f64::INFINITY));
    assert!(!StorageTolerance::default().admits(1., 1. + f64::EPSILON));
    assert!(StorageTolerance::default().admits(-0., -0.));
    assert!(!StorageTolerance {
        absolute: -1.,
        relative: 0.
    }
    .admits(1., 1.));
    let plan = || {
        Plan::prepare(
            &[active(Shape::Scalar)],
            &[Op::Constant(Shape::Scalar, &[0.1]), Op::Mul(0, 1)],
            2,
            true,
        )
        .unwrap()
    };
    match plan().into_smallest_within(t).unwrap() {
        StoragePlan::Binary16(p) => {
            assert_eq!(p.storage_report().changed_elements, 1);
        }
        _ => panic!("expected half storage"),
    }
    assert!(matches!(
        plan()
            .into_smallest_within(StorageTolerance::default())
            .unwrap(),
        StoragePlan::Float64(_)
    ));
    // 2049 is inexact in both half formats but exactly representable in f32.
    let p = Plan::prepare(
        &[active(Shape::Vector(1))],
        &[Op::Glm {
            family: Family::PoissonLog,
            input: 0,
            log_scale: None,
            rows: 1,
            matrix: &[1.],
            y: &[2049.],
        }],
        1,
        true,
    )
    .unwrap();
    assert!(matches!(
        p.into_smallest_within(StorageTolerance {
            absolute: 10.,
            relative: 0.
        })
        .unwrap(),
        StoragePlan::Float32(_)
    ));
}

#[test]
fn special_scalar_and_point_compose_and_recover() {
    use axiomad_v2::v4_bulk::{SimdBackend, StoragePolicy};
    use axiomad_v2::v4_probability::Density;
    use axiomad_v2::v4_special::{point_density, Bessel, Cdf, SpecialFunction, Tail};
    let input = [active(Shape::Vector(3)), active(Shape::Scalar)];
    let f = SpecialFunction::Cdf {
        distribution: Cdf::Beta {
            alpha: 2.,
            beta: 3.,
        },
        tail: Tail::Lower,
        logarithmic: true,
    };
    let ops = [
        Op::Special {
            input: 0,
            function: SpecialFunction::PointDensity(Density::GammaShapeRate),
        },
        Op::Special {
            input: 1,
            function: f,
        },
        Op::Mul(2, 3),
    ];
    let p = Plan::prepare(&input, &ops, 4, true).unwrap();
    let mut m = p.mixed_workspace();
    let mut w = p.workspace();
    let x = [3.2, 0.8, 1.5, 0.4];
    let d = [0.1, -0.2, 0.3, -0.4];
    let e = point_density(Density::GammaShapeRate, x[0], x[1], x[2]).unwrap();
    let a = f.scalar_jet(x[3]).unwrap();
    let h = e.hvp([d[0], d[1], d[2]]).unwrap();
    let et = e.gradient[0] * d[0] + e.gradient[1] * d[1] + e.gradient[2] * d[2];
    let (v, g, hv) = m.hvp(&x, &d).unwrap();
    close(v, e.value * a.value);
    for i in 0..3 {
        close(g[i], e.gradient[i] * a.value);
        close(hv[i], h[i] * a.value + e.gradient[i] * a.first * d[3]);
    }
    close(g[3], e.value * a.first);
    close(hv[3], et * a.first + e.value * a.second * d[3]);
    let expected = (v, g.to_vec(), hv.to_vec());
    CALLS.with(|c| c.set(0));
    TRACK.with(|t| t.set(true));
    for _ in 0..8 {
        assert!(m.hvp(&[x[0], x[1], x[2], 1.], &d).is_err());
        assert_eq!(
            m.hvp(&x, &d).unwrap(),
            (expected.0, expected.1.as_slice(), expected.2.as_slice())
        );
        assert_eq!(w.gradient(&x).unwrap(), (expected.0, expected.1.as_slice()));
    }
    TRACK.with(|t| t.set(false));
    assert_eq!(CALLS.with(Cell::get), 0);
    let compact = p.into_float32(StoragePolicy::Exact).unwrap();
    assert!(compact
        .workspace32(SimdBackend::Scalar)
        .unwrap()
        .gradient(&x)
        .is_err());
    assert_eq!(
        compact.mixed64().hvp(&x, &d).unwrap(),
        (expected.0, expected.1.as_slice(), expected.2.as_slice())
    );
    assert!(Plan::prepare(
        &[active(Shape::Scalar)],
        &[Op::Special {
            input: 0,
            function: SpecialFunction::Bessel {
                kind: Bessel::First,
                order: 33
            }
        }],
        1,
        true
    )
    .is_err());
    assert!(Plan::prepare(&[active(Shape::Vector(2))], &[ops[0]], 1, true).is_err());
}

#[test]
fn special_constant_folding_and_inactive_input_semantics() {
    use axiomad_v2::v4_bulk::OptimizationOptions;
    use axiomad_v2::v4_special::SpecialFunction;
    let ins = [active(Shape::Scalar), inactive(Shape::Scalar)];
    let ops = [
        Op::Constant(Shape::Scalar, &[1.]),
        Op::Special {
            input: 2,
            function: SpecialFunction::LogGamma,
        },
        Op::Special {
            input: 1,
            function: SpecialFunction::LogGamma,
        },
        Op::Add(0, 3),
        Op::Add(5, 4),
    ];
    let baseline = Plan::prepare(&ins, &ops, 6, true).unwrap();
    let (folded, report) =
        Plan::prepare_optimized(&ins, &ops, 6, true, OptimizationOptions::default()).unwrap();
    assert!(report.folded_fixed_ops >= 1);
    let mut w = baseline.mixed_workspace();
    let mut f = folded.mixed_workspace();
    for x in [[1., 1.], [2., 2.], [3., 5.]] {
        assert_eq!(w.hvp(&x, &[0.5]).unwrap(), f.hvp(&x, &[0.5]).unwrap());
    }
    assert!(f.hvp(&[1., 0.], &[0.5]).is_err());
}

#[test]
fn round58_softmax_liveness_and_zero_allocation() {
    // Force the softmax result to remain live past later primal operations;
    // both reverse seeds and primal output are used for the VJP.
    let ins = [active(Shape::Vector(3)), inactive(Shape::Vector(3))];
    let ops = [
        Op::Softmax(0),
        Op::Mul(2, 1),
        Op::Sum(3),
        Op::NegHalfSquaredNorm(2),
        Op::Add(4, 5),
    ];
    let p = Plan::prepare(&ins, &ops, 6, true).unwrap();
    let q = Plan::prepare(&ins, &ops, 6, false).unwrap();
    let mut w = p.mixed_workspace();
    let mut other = q.mixed_workspace();
    for x in [
        [0., 0., 0., 1., -2., 3.],
        [1000., 999., -2000., 2., 3., 5.],
        [0., -40., -41., 1., 2., 3.],
    ] {
        let d = [1., -0.7, 0.1];
        let (v, g, h) = w.hvp(&x, &d).unwrap();
        assert_eq!((v, g, h), other.hvp(&x, &d).unwrap());
        close(g.iter().sum(), 0.);
        close(h.iter().sum(), 0.);
        assert_eq!(p.workspace().gradient(&x).unwrap(), (v, g));
        CALLS.with(|c| c.set(0));
        TRACK.with(|t| t.set(true));
        let result = w.hvp(&x, &d);
        TRACK.with(|t| t.set(false));
        assert!(result.is_ok());
        assert_eq!(CALLS.with(Cell::get), 0);
    }
}

#[test]
fn round58_constant_folding_and_domain_guards() {
    use axiomad_v2::v4_bulk::{OptimizationOptions, SimdBackend, StoragePolicy};
    use axiomad_v2::v4_special::{LambertBranch, SpecialFunction};
    let s = [active(Shape::Scalar)];
    let ops = [
        Op::Constant(Shape::Vector(3), &[1., 2., 3.]),
        Op::Softmax(1),
        Op::Sum(2),
        Op::Add(0, 3),
    ];
    let p = Plan::prepare(&s, &ops, 4, true).unwrap();
    let (q, r) =
        Plan::prepare_optimized(&s, &ops, 4, true, OptimizationOptions::default()).unwrap();
    assert!(r.folded_fixed_ops >= 2);
    assert_eq!(
        p.mixed_workspace().hvp(&[1.], &[2.]).unwrap(),
        q.mixed_workspace().hvp(&[1.], &[2.]).unwrap()
    );
    assert!(Plan::prepare(&s, &[Op::Softmax(0), Op::Sum(1)], 2, true).is_err());
    assert!(Plan::prepare(
        &s,
        &[Op::Special {
            input: 0,
            function: SpecialFunction::LogSumExp
        }],
        1,
        true
    )
    .is_err());
    let ins = [active(Shape::Vector(2))];
    let ops = [Op::Softmax(0), Op::Sum(1)];
    let p = Plan::prepare(&ins, &ops, 2, true)
        .unwrap()
        .into_float32(StoragePolicy::Exact)
        .unwrap();
    assert!(p
        .workspace32(SimdBackend::Scalar)
        .unwrap()
        .gradient(&[1., 2.])
        .is_err());
    assert!(p
        .workspace64(SimdBackend::Scalar)
        .unwrap()
        .gradient(&[1., 2.])
        .is_ok());
    let p = Plan::prepare(
        &s,
        &[Op::Special {
            input: 0,
            function: SpecialFunction::LambertW(LambertBranch::Lower),
        }],
        1,
        true,
    )
    .unwrap();
    let mut w = p.mixed_workspace();
    for x in [-1., 0., 1., f64::NAN] {
        assert!(w.hvp(&[x], &[1.]).is_err());
    }
    assert!(w.hvp(&[-0.1], &[1.]).is_ok());
}

#[test]
fn round58_active_cdf_complement_and_cross_partials() {
    use axiomad_v2::v4_probability::Density;
    use axiomad_v2::v4_special::{active_cdf, Tail};
    for (family, x) in [
        (Density::GammaShapeRate, [2., 3., 1.]),
        (Density::BetaShapes, [1., 2., 0.4]),
        (Density::BetaShapes, [2., 1., 0.6]),
    ] {
        let p = active_cdf(family, x[0], x[1], x[2], Tail::Lower, false).unwrap();
        let q = active_cdf(family, x[0], x[1], x[2], Tail::Upper, false).unwrap();
        close(p.value + q.value, 1.);
        for i in 0..3 {
            close(p.gradient[i] + q.gradient[i], 0.);
            for j in 0..3 {
                close(p.hessian[i][j], p.hessian[j][i]);
                close(p.hessian[i][j] + q.hessian[i][j], 0.);
            }
        }
        // Integer shape beta must retain derivatives of zero-valued terms.
        if family == Density::BetaShapes {
            assert!(p.gradient[0] < 0. && p.gradient[1] > 0.);
        }
    }
}

#[test]
fn required_certificate_preserves_graph_event_lifetimes() {
    // Hand-derived event schedule. Four scalar inputs (one inactive and one
    // disconnected), followed by multiplication, addition, repeated operands,
    // and a disconnected tail. n=8, reverse event=16-r, export=17.
    let inputs = [
        active(Shape::Scalar),
        active(Shape::Scalar),
        inactive(Shape::Scalar),
        active(Shape::Scalar),
    ];
    let ops = [Op::Mul(0, 2), Op::Add(4, 1), Op::Mul(5, 5), Op::Add(3, 2)];
    let expected_primal = [
        (0, 0, 4, 1),
        (1, 1, 5, 1),
        (2, 2, 12, 1),
        (3, 3, 7, 1),
        (4, 4, 5, 1),
        (5, 5, 10, 1),
        (6, 6, 8, 1),
        (7, 7, 7, 1),
    ];
    let expected_adjoint = [
        (0, 12, 17, 1),
        (1, 11, 17, 1),
        (4, 11, 12, 1),
        (5, 10, 11, 1),
        (6, 8, 10, 1),
    ];
    for reuse in [false, true] {
        let (_, certificate) = Plan::prepare_with_layout(&inputs, &ops, 6, reuse).unwrap();
        let fields = |entries: &[axiomad_v2::v4_bulk::LayoutEntry]| {
            let mut rows: Vec<_> = entries
                .iter()
                .map(|a| (a.register, a.first, a.last, a.len))
                .collect();
            rows.sort_unstable();
            rows
        };
        assert_eq!(fields(&certificate.primal), expected_primal);
        assert_eq!(fields(&certificate.adjoint), expected_adjoint);
    }
}

#[test]
fn scalar_arithmetic_value_gradient_and_hvp() {
    use axiomad_v2::v4_bulk::SimdBackend;
    use axiomad_v2::v4_special::SpecialFunction as F;
    // Independent analytic fixtures, not the native local-jet providers.
    for (f, x, value, first, second) in [
        (F::Neg, 2., -2., -1., 0.),
        (F::Square, 3., 9., 6., 2.),
        (F::Reciprocal, -2., -0.5, -0.25, -0.25),
        (F::Sqrt, 4., 2., 0.25, -0.03125),
    ] {
        for reuse in [false, true] {
            let p = Plan::prepare(&[active(Shape::Scalar)], &[Op::Special { input: 0, function: f }], 1, reuse).unwrap();
            let mut m = p.mixed_workspace();
            let mut w = p.workspace_with_backend(SimdBackend::Scalar).unwrap();
            let (v,g,h) = m.hvp(&[x], &[3.]).unwrap();
            close(v,value); close(g[0],first); close(h[0],3.*second);
            let (v,g) = w.gradient(&[x]).unwrap();
            close(v,value); close(g[0],first);
            if matches!(f,F::Reciprocal|F::Sqrt) {
                assert!(m.hvp(&[0.], &[1.]).is_err());
                assert!(m.hvp(&[-0.], &[1.]).is_err());
                assert!(m.hvp(&[f64::INFINITY], &[1.]).is_err());
                assert!(m.hvp(&[x], &[3.]).is_ok());
            }
        }
    }
    for reuse in [false, true] {
        let p = Plan::prepare(&[active(Shape::Vector(2))], &[Op::Special { input: 0, function: F::Divide }], 1, reuse).unwrap();
        let mut m = p.mixed_workspace();
        let (v,g,h) = m.hvp(&[6.,2.], &[2.,3.]).unwrap();
        close(v,3.); close(g[0],0.5); close(g[1],-1.5);
        close(h[0],-0.75); close(h[1],4.);
        assert!(m.hvp(&[6.,0.], &[2.,3.]).is_err());
        assert!(m.hvp(&[6.,2.], &[2.,3.]).is_ok());
        let p = Plan::prepare(&[active(Shape::Vector(3))], &[Op::Special { input: 0, function: F::Fma }], 1, reuse).unwrap();
        let mut m = p.mixed_workspace();
        let (v,g,h) = m.hvp(&[3.,5.,7.], &[2.,4.,8.]).unwrap();
        assert_eq!((v,g,h),(22., &[5.,3.,1.][..], &[4.,2.,0.][..]));
        // Separates one fused rounding from a rounded multiply followed by add.
        let e = 2f64.powi(-27);
        let (v,_,_) = m.hvp(&[1.+e,1.-e,-1.], &[0.;3]).unwrap();
        assert_eq!(v,-e*e);
        assert_eq!((1.+e)*(1.-e)-1.,0.);
    }
    for (op,value,g,h) in [
        (Op::Add(0,1),7.,[1.,1.],[0.,0.]),
        (Op::Sub(0,1),-1.,[1.,-1.],[0.,0.]),
        (Op::Mul(0,1),12.,[4.,3.],[5.,2.]),
    ] {
        let p = Plan::prepare(&[active(Shape::Scalar);2], &[op], 2, true).unwrap();
        assert_eq!(p.mixed_workspace().hvp(&[3.,4.], &[2.,5.]).unwrap(), (value,&g[..],&h[..]));
    }
}

#[test]
fn checked_scalar_arithmetic_value_gradient_and_hvp() {
    use axiomad_v2::v4_special::SpecialFunction as F;
    // Independent analytic fixtures, not the native local-jet providers.
    for (f, x, value, first, second) in [
        (F::Neg, 2., -2., -1., 0.),
        (F::Square, 3., 9., 6., 2.),
        (F::Reciprocal, -2., -0.5, -0.25, -0.25),
        (F::Sqrt, 4., 2., 0.25, -0.03125),
    ] {
        for reuse in [false, true] {
            let p = Plan::prepare(&[active(Shape::Scalar)], &[Op::Special { input: 0, function: f }], 1, reuse).unwrap();
            let mut m = p.checked_workspace().unwrap();
            let mut w = p.checked_workspace().unwrap();
            let (v,g,h) = m.hvp(&[x], &[3.]).unwrap();
            close(v,value); close(g[0],first); close(h[0],3.*second);
            let (v,g) = w.gradient(&[x]).unwrap();
            close(v,value); close(g[0],first);
            if matches!(f,F::Reciprocal|F::Sqrt) {
                assert!(m.hvp(&[0.], &[1.]).is_err());
                assert!(m.hvp(&[-0.], &[1.]).is_err());
                assert!(m.hvp(&[f64::INFINITY], &[1.]).is_err());
                assert!(m.hvp(&[x], &[3.]).is_ok());
            }
        }
    }
    for reuse in [false, true] {
        let p = Plan::prepare(&[active(Shape::Vector(2))], &[Op::Special { input: 0, function: F::Divide }], 1, reuse).unwrap();
        let mut m = p.checked_workspace().unwrap();
        let (v,g,h) = m.hvp(&[6.,2.], &[2.,3.]).unwrap();
        close(v,3.); close(g[0],0.5); close(g[1],-1.5);
        close(h[0],-0.75); close(h[1],4.);
        assert!(m.hvp(&[6.,0.], &[2.,3.]).is_err());
        assert!(m.hvp(&[6.,2.], &[2.,3.]).is_ok());
        let p = Plan::prepare(&[active(Shape::Vector(3))], &[Op::Special { input: 0, function: F::Fma }], 1, reuse).unwrap();
        let mut m = p.checked_workspace().unwrap();
        let (v,g,h) = m.hvp(&[3.,5.,7.], &[2.,4.,8.]).unwrap();
        assert_eq!((v,g,h),(22., &[5.,3.,1.][..], &[4.,2.,0.][..]));
        // Separates one fused rounding from a rounded multiply followed by add.
        let e = 2f64.powi(-27);
        let (v,_,_) = m.hvp(&[1.+e,1.-e,-1.], &[0.;3]).unwrap();
        assert_eq!(v,-e*e);
        assert_eq!((1.+e)*(1.-e)-1.,0.);
    }
    for (op,value,g,h) in [
        (Op::Add(0,1),7.,[1.,1.],[0.,0.]),
        (Op::Sub(0,1),-1.,[1.,-1.],[0.,0.]),
        (Op::Mul(0,1),12.,[4.,3.],[5.,2.]),
    ] {
        let p = Plan::prepare(&[active(Shape::Scalar);2], &[op], 2, true).unwrap();
        assert_eq!(p.checked_workspace().unwrap().hvp(&[3.,4.], &[2.,5.]).unwrap(), (value,&g[..],&h[..]));
    }
}

#[test]
fn integer_checked_workspace_matches_existing_schedule() {
    use axiomad_v2::v4_special::SpecialFunction as F;
    for reuse in [false, true] {
        for (f, shape, input, direction) in [
            (F::Neg, Shape::Scalar, vec![2.], vec![3.]),
            (F::Square, Shape::Scalar, vec![3.], vec![2.]),
            (F::Reciprocal, Shape::Scalar, vec![3.], vec![2.]),
            (F::Sqrt, Shape::Scalar, vec![2.], vec![3.]),
            (F::Divide, Shape::Vector(2), vec![7., 3.], vec![2., 4.]),
            (F::Fma, Shape::Vector(3), vec![3., 5., 7.], vec![2., 4., 8.]),
        ] {
            let p = Plan::prepare(&[active(shape)], &[Op::Special { input: 0, function: f }], 1, reuse).unwrap();
            let mut a = p.checked_workspace().unwrap();
            let mut b = p.integer_checked_workspace().unwrap();
            assert_eq!(a.hvp(&input, &direction).unwrap(), b.hvp(&input, &direction).unwrap());
            assert_eq!(a.gradient(&input).unwrap(), b.gradient(&input).unwrap());
        }
        for op in [Op::Add(0,1), Op::Sub(0,1), Op::Mul(0,1)] {
            let p = Plan::prepare(&[active(Shape::Scalar);2], &[op], 2, reuse).unwrap();
            let mut a = p.checked_workspace().unwrap();
            let mut b = p.integer_checked_workspace().unwrap();
            assert_eq!(a.hvp(&[3.,4.], &[2.,5.]).unwrap(), b.hvp(&[3.,4.], &[2.,5.]).unwrap());
        }
    }
    let p=Plan::prepare(&[active(Shape::Scalar);2], &[Op::Add(0,1)],2,true).unwrap();
    let mut w=p.integer_checked_workspace().unwrap();
    assert!(w.gradient(&[1.,f64::from_bits(1)]).is_err());
    assert!(w.hvp(&[1.,2.], &[f64::NAN,0.]).is_err());
    assert_eq!(w.gradient(&[1.,2.]).unwrap(),(3.,&[1.,1.][..]));
}

#[test]
fn checked_workspace_fails_closed_and_recovers() {
    let p=Plan::prepare(&[active(Shape::Scalar);2], &[Op::Add(0,1)],2,true).unwrap();
    let mut w=p.checked_workspace().unwrap();
    assert!(w.gradient(&[1.,f64::from_bits(1)]).is_err());
    assert_eq!(w.gradient(&[1.,2.]).unwrap(),(3.,&[1.,1.][..]));
    assert!(w.hvp(&[1.,2.], &[f64::NAN,0.]).is_err());
    let p=Plan::prepare(&[active(Shape::Scalar)], &[Op::Mul(0,0),Op::Add(1,1)],2,true).unwrap();
    assert_eq!(p.checked_workspace().unwrap().hvp(&[3.], &[4.]).unwrap(), (18.,&[12.][..],&[16.][..]));
}

#[test]
fn integer_checked_negation_dag_active_order_and_reuse() {
    use axiomad_v2::v4_special::SpecialFunction as F;
    let inputs = [
        Input { shape: Shape::Scalar, active: false },
        active(Shape::Scalar),
        active(Shape::Scalar),
    ];
    let literal = [-7.0];
    let mut ops = vec![Op::Constant(Shape::Scalar, &literal)];
    // Independent exact reference: every node is (source root, parity).
    let mut ref_nodes = vec![(0usize, false), (1, false), (2, false), (3, false)];
    let mut state = 0x9182_7374_1234_5678u64;
    for i in 0..96 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        let parent = if i % 3 == 0 { ref_nodes.len()-1 } else { state as usize % ref_nodes.len() };
        ops.push(Op::Special { input: parent, function: F::Neg });
        let (root, odd) = ref_nodes[parent];
        ref_nodes.push((root, !odd));
    }
    let direction = [-f64::MAX, f64::from_bits(1)];
    for reuse in [false, true] {
        for (output, &(root, odd)) in ref_nodes.iter().enumerate() {
            let p = Plan::prepare(&inputs, &ops, output, reuse).unwrap();
            let mut workspace = p.integer_checked_workspace().unwrap();
            let mut gradient = [0., 0.];
            if root == 1 || root == 2 {
                gradient[root-1] = if odd { -1. } else { 1. };
            }
            for values in [[-0., f64::MAX, f64::from_bits(1)], [3., -0., -f64::MAX]] {
                let a = if root == 3 { literal[0] } else { values[root] };
                let expected = if odd { -a } else { a };
                let (v,g,h) = workspace.hvp(&values,&direction).unwrap();
                assert_eq!(v.to_bits(),expected.to_bits());
                assert_eq!(g,&gradient);
                assert_eq!(h,&[0.,0.]);
                assert!(workspace.hvp(&values,&[f64::NAN,0.]).is_err());
                let (v,g) = workspace.gradient(&values).unwrap();
                assert_eq!(v.to_bits(),expected.to_bits());
                assert_eq!(g,&gradient);
            }
        }
    }
}

#[test]
fn integer_checked_negation_mixed_graph_pullback() {
    use axiomad_v2::v4_special::SpecialFunction as F;
    // f(x,y) = (-x)*y + (-(-x))*x = x^2-xy.
    let ops = [
        Op::Special { input: 0, function: F::Neg },
        Op::Mul(2,1),
        Op::Special { input: 2, function: F::Neg },
        Op::Mul(4,0),
        Op::Add(3,5),
    ];
    for reuse in [false,true] {
        let p = Plan::prepare(&[active(Shape::Scalar);2], &ops, 6, reuse).unwrap();
        let mut w = p.integer_checked_workspace().unwrap();
        for (x,y,dx,dy) in [(3.,5.,2.,-7.), (-4.,2.,-3.,8.), (0.,0.,1.,2.)] {
            let (v,g,h) = w.hvp(&[x,y],&[dx,dy]).unwrap();
            assert_eq!(v,x*x-x*y);
            assert_eq!(g,&[2.*x-y,-x]);
            assert_eq!(h,&[2.*dx-dy,-dx]);
        }
    }
}
