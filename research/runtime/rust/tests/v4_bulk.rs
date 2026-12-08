use axiomad_v2::v4_bulk::{Input, Op, Plan, Shape};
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
}
impl Dual {
    fn c(v: f64) -> Self {
        Self { v, d: [0.; 4] }
    }
    fn add(self, b: Self) -> Self {
        Self {
            v: self.v + b.v,
            d: std::array::from_fn(|j| self.d[j] + b.d[j]),
        }
    }
    fn sub(self, b: Self) -> Self {
        Self {
            v: self.v - b.v,
            d: std::array::from_fn(|j| self.d[j] - b.d[j]),
        }
    }
    fn mul(self, b: Self) -> Self {
        Self {
            v: self.v * b.v,
            d: std::array::from_fn(|j| self.d[j] * b.v + self.v * b.d[j]),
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
        }
    }
}
