//! Precision comparison on exactly representable data and inputs. This
//! separates arithmetic effects from data quantization. No per-call certificate.
use axiomad_v2::v4_bulk::{Family, Input, Op, Plan, Shape, SimdBackend, StoragePolicy};
use std::{hint::black_box, time::Instant};
fn median(mut f: impl FnMut(), passes: usize) -> f64 {
    f();
    let mut times = [0.; 9];
    for t in &mut times {
        let start = Instant::now();
        for _ in 0..passes {
            f();
        }
        *t = start.elapsed().as_secs_f64() * 1e6 / passes as f64;
    }
    times.sort_by(f64::total_cmp);
    times[4]
}
fn active(shape: Shape) -> Input {
    Input {
        shape,
        active: true,
    }
}
fn error(a: &[f64], b: &[f32]) -> f64 {
    a.iter()
        .zip(b)
        .map(|(&a, &b)| (a - f64::from(b)).abs() / (1. + a.abs()))
        .fold(0., f64::max)
}
fn main() {
    println!("model,n,backend,storage_bits,compute_bits,gradient_us,hvp_us,gradient_workspace_bytes,hvp_workspace_bytes,fixed_data_bytes,max_scaled_value_error,max_scaled_gradient_error,max_scaled_hvp_error");
    for n in [64, 1024, 16384, 65536] {
        let x = (0..2 * n + 1)
            .map(|i| f64::from((i % 31) as f32 / 32. - 0.5))
            .collect::<Vec<_>>();
        let d = vec![0.125; 2 * n + 1];
        let c = vec![0.125; n];
        let ins = [
            active(Shape::Vector(n)),
            active(Shape::Vector(n)),
            active(Shape::Scalar),
        ];
        let ops = [
            Op::Constant(Shape::Vector(n), &c),
            Op::Add(0, 3),
            Op::Sub(4, 1),
            Op::Mul(4, 5),
            Op::Scale(2, 6),
            Op::NegHalfSquaredNorm(7),
            Op::Sum(4),
            Op::Add(8, 9),
        ];
        run("vector", n, &ins, &ops, 10, &x, &d);
    }
    for family in [
        Family::NormalLogScale,
        Family::BernoulliLogit,
        Family::PoissonLog,
    ] {
        for n in [100, 1000, 5000, 50000] {
            let p = 4;
            let x = (0..n * p)
                .map(|i| f64::from(((i * 97 + i / p * 13) % 127) as f32 / 128. - 0.5))
                .collect::<Vec<_>>();
            let y = (0..n)
                .map(|i| match family {
                    Family::NormalLogScale => (i % 11) as f64 / 8.,
                    Family::BernoulliLogit => (i % 2) as f64,
                    Family::PoissonLog => (i % 7) as f64,
                })
                .collect::<Vec<_>>();
            let ins = [active(Shape::Vector(p)), active(Shape::Scalar)];
            let op = [Op::Glm {
                family,
                input: 0,
                log_scale: (family == Family::NormalLogScale).then_some(1),
                rows: n,
                matrix: &x,
                y: &y,
            }];
            run(
                match family {
                    Family::NormalLogScale => "normal",
                    Family::BernoulliLogit => "bernoulli",
                    Family::PoissonLog => "poisson",
                },
                n,
                &ins,
                &op,
                2,
                &[0.125, -0.25, 0.375, -0.125, 0.25],
                &[0.25, 0.125, -0.25, 0.375, -0.125],
            );
        }
    }
}
fn run(model: &str, n: usize, ins: &[Input], ops: &[Op<'_>], output: usize, x: &[f64], d: &[f64]) {
    let p = Plan::prepare(ins, ops, output, true).unwrap();
    let compact = Plan::prepare(ins, ops, output, true)
        .unwrap()
        .into_float32(StoragePolicy::Exact)
        .unwrap();
    let mut reference = p.mixed_workspace();
    let (rv, rg, rh) = reference.hvp(x, d).unwrap();
    let (rg, rh) = (rg.to_vec(), rh.to_vec());
    let mut m64 = compact.mixed64();
    let mut m32 = compact.mixed32();
    let (v, g, h) = m64.hvp(x, d).unwrap();
    assert_eq!(rv.to_bits(), v.to_bits());
    assert!(rg
        .iter()
        .chain(&rh)
        .zip(g.iter().chain(h))
        .all(|(a, b)| a.to_bits() == b.to_bits()));
    let (v, g, h) = m32.hvp(x, d).unwrap();
    let errs = (
        (rv - f64::from(v)).abs() / (1. + rv.abs()),
        error(&rg, g),
        error(&rh, h),
    );
    assert!(
        errs.0.max(errs.1).max(errs.2) < 0.02,
        "{model} {n} {errs:?}"
    );
    let passes = (32768 / n).clamp(8, 512);
    let h64 = median(
        || {
            black_box(reference.hvp(black_box(x), black_box(d)).unwrap());
        },
        passes,
    );
    let hc = median(
        || {
            black_box(m64.hvp(black_box(x), black_box(d)).unwrap());
        },
        passes,
    );
    let h32 = median(
        || {
            black_box(m32.hvp(black_box(x), black_box(d)).unwrap());
        },
        passes,
    );
    for b in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512]
        .into_iter()
        .filter(|b| b.available())
    {
        let mut a = p.workspace_with_backend(b).unwrap();
        let mut c = compact.workspace64(b).unwrap();
        let mut f = compact.workspace32(b).unwrap();
        let (av, ag) = a.gradient(x).unwrap();
        let (cv, cg) = c.gradient(x).unwrap();
        assert_eq!(av.to_bits(), cv.to_bits());
        assert!(ag.iter().zip(cg).all(|(a, b)| a.to_bits() == b.to_bits()));
        let (fv, fg) = f.gradient(x).unwrap();
        let e = ((av - f64::from(fv)).abs() / (1. + av.abs()), error(ag, fg));
        let a_t = median(
            || {
                black_box(a.gradient(black_box(x)).unwrap());
            },
            passes,
        );
        let c_t = median(
            || {
                black_box(c.gradient(black_box(x)).unwrap());
            },
            passes,
        );
        let f_t = median(
            || {
                black_box(f.gradient(black_box(x)).unwrap());
            },
            passes,
        );
        println!(
            "{model},{n},{b:?},64,64,{a_t:.5},{h64:.5},{},{},{},0,0,0",
            a.buffer_bytes(),
            reference.buffer_bytes(),
            p.constant_bytes()
        );
        println!(
            "{model},{n},{b:?},32,64,{c_t:.5},{hc:.5},{},{},{},0,0,0",
            c.buffer_bytes(),
            m64.buffer_bytes(),
            compact.constant_bytes()
        );
        println!(
            "{model},{n},{b:?},32,32,{f_t:.5},{h32:.5},{},{},{},{:.9e},{:.9e},{:.9e}",
            f.buffer_bytes(),
            m32.buffer_bytes(),
            compact.constant_bytes(),
            e.0,
            e.1,
            errs.2
        );
    }
}
