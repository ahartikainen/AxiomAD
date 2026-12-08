//! Matched scalar/SIMD and preparation-time constant-folding measurements.
//! No approximate transcendental kernels or architecture-specific build flags.
use axiomad_v2::v4_bulk::{Input, Op, OptimizationOptions, Plan, Shape, SimdBackend};
use std::{hint::black_box, time::Instant};
const REPEATS: usize = 9;
fn median(mut f: impl FnMut(), passes: usize) -> f64 {
    f();
    let mut t = [0.; REPEATS];
    for r in &mut t {
        let t = Instant::now();
        for _ in 0..passes {
            f();
        }
        *r = t.elapsed().as_secs_f64() * 1e6 / passes as f64;
    }
    t.sort_by(f64::total_cmp);
    t[REPEATS / 2]
}
fn active(shape: Shape) -> Input {
    Input {
        shape,
        active: true,
    }
}
fn main() {
    println!("kind,n,backend,prepare_us,gradient_us,workspace_bytes,metadata_bytes,fixed_data_bytes,forward_ops,folded_ops,removed_registers");
    for n in [64, 1024, 16384, 65536] {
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
        let start = Instant::now();
        let p = Plan::prepare(&ins, &ops, 9, true).unwrap();
        let prep = start.elapsed().as_secs_f64() * 1e6;
        let x = (0..2 * n + 1)
            .map(|i| (i % 131) as f64 / 70. - 0.5)
            .collect::<Vec<_>>();
        let (v, g) = {
            let mut w = p.workspace_with_backend(SimdBackend::Scalar).unwrap();
            let (v, g) = w.gradient(&x).unwrap();
            (v, g.to_vec())
        };
        for backend in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512] {
            if !backend.available() {
                continue;
            }
            let mut w = p.workspace_with_backend(backend).unwrap();
            let (f, gg) = w.gradient(&x).unwrap();
            assert_eq!(f.to_bits(), v.to_bits());
            assert!(g.iter().zip(gg).all(|(a, b)| a.to_bits() == b.to_bits()));
            let t = median(
                || {
                    black_box(w.gradient(black_box(&x)).unwrap());
                },
                (65536 / n).max(8),
            );
            println!(
                "simd,{n},{backend:?},{prep:.4},{t:.4},{},{},{},{},0,0",
                w.buffer_bytes(),
                p.metadata_bytes(),
                p.constant_bytes(),
                p.stats().forward_ops
            );
        }
    }
    for n in [1024, 8192, 32768] {
        let k = 16;
        let matrix = (0..n * k)
            .map(|i| (i % 97) as f64 / 61. - 0.5)
            .collect::<Vec<_>>();
        let c = (0..k).map(|i| i as f64 / 19. - 0.4).collect::<Vec<_>>();
        let ins = [active(Shape::Vector(n))];
        let ops = [
            Op::Constant(Shape::Vector(k), &c),
            Op::MatVec {
                input: 1,
                rows: n,
                matrix: &matrix,
            },
            Op::Mul(0, 2),
            Op::Sum(3),
        ];
        let start = Instant::now();
        let p = Plan::prepare(&ins, &ops, 4, true).unwrap();
        let prep = start.elapsed().as_secs_f64() * 1e6;
        let start = Instant::now();
        let (q, r) =
            Plan::prepare_optimized(&ins, &ops, 4, true, OptimizationOptions::default()).unwrap();
        let opt = start.elapsed().as_secs_f64() * 1e6;
        assert_eq!(r.folded_fixed_ops, 1);
        assert!(!r.fixed_data_fell_back);
        let x = (0..n)
            .map(|i| (i % 113) as f64 / 67. - 0.5)
            .collect::<Vec<_>>();
        let mut a = p.workspace_with_backend(SimdBackend::Scalar).unwrap();
        let mut b = q.workspace_with_backend(SimdBackend::Scalar).unwrap();
        let (v, g) = a.gradient(&x).unwrap();
        let (vv, gg) = b.gradient(&x).unwrap();
        assert_eq!(v.to_bits(), vv.to_bits());
        assert!(g.iter().zip(gg).all(|(a, b)| a.to_bits() == b.to_bits()));
        for (label, plan, prep, folded, removed) in [
            ("direct", &p, prep, 0, 0),
            (
                "folded",
                &q,
                opt,
                r.folded_fixed_ops,
                r.fixed_data_removed_registers,
            ),
        ] {
            let mut w = plan.workspace_with_backend(SimdBackend::Scalar).unwrap();
            let t = median(
                || {
                    black_box(w.gradient(black_box(&x)).unwrap());
                },
                (65536 / n).max(8),
            );
            println!(
                "fold_{label},{n},Scalar,{prep:.4},{t:.4},{},{},{},{},{folded},{removed}",
                w.buffer_bytes(),
                plan.metadata_bytes(),
                plan.constant_bytes(),
                plan.stats().forward_ops
            );
        }
    }
}
