//! Compare compact storage and packed likelihood evaluation with the same
//! exactly representable data and directions. Numerical errors are measured,
//! not certified end-to-end bounds. No Stan comparison is implied.
use axiomad_v2::v4_bulk::{
    CompactPlan, Family, FixedData, Input, Op, Plan, Shape, SimdBackend, StoragePolicy,
};
use std::{hint::black_box, time::Instant};
fn median(mut f: impl FnMut(), passes: usize) -> f64 {
    f();
    let mut ts = [0.; 9];
    for t in &mut ts {
        let now = Instant::now();
        for _ in 0..passes {
            f();
        }
        *t = now.elapsed().as_secs_f64() * 1e6 / passes as f64;
    }
    ts.sort_by(f64::total_cmp);
    ts[4]
}
fn err(a: f64, b: f64) -> f64 {
    (a - b).abs() / (1. + a.abs())
}
fn errors<T: Copy + Into<f64>>(v: f64, g: &[f64], h: &[f64], w: T, b: &[T], c: &[T]) -> [f64; 3] {
    [
        err(v, w.into()),
        g.iter()
            .zip(b)
            .map(|(&a, &b)| err(a, b.into()))
            .fold(0., f64::max),
        h.iter()
            .zip(c)
            .map(|(&a, &b)| err(a, b.into()))
            .fold(0., f64::max),
    ]
}
struct Work<'a> {
    model: &'a str,
    n: usize,
    x: &'a [f64],
    d: &'a [f64],
    v: f64,
    g: &'a [f64],
    h: &'a [f64],
    passes: usize,
}
#[allow(clippy::too_many_arguments)]
fn print_result(
    w: &Work<'_>,
    storage: &str,
    blocked: bool,
    b: SimdBackend,
    bits: u32,
    gt: f64,
    ht: f64,
    bytes: usize,
    gb: usize,
    hb: usize,
    e: [f64; 3],
) {
    println!(
        "{},{},{},{},{b:?},{bits},{gt:.5},{ht:.5},{bytes},{gb},{hb},{:.9e},{:.9e},{:.9e}",
        w.model,
        w.n,
        storage,
        u8::from(blocked),
        e[0],
        e[1],
        e[2]
    );
}
fn compact<D: FixedData>(w: &Work<'_>, storage: &str, p: CompactPlan<D>, blocked: bool) {
    let p = if blocked {
        p.with_blocked_glm().with_blocked_logit()
    } else {
        p
    };
    for b in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512]
        .into_iter()
        .filter(|b| b.available())
    {
        if !blocked && b != SimdBackend::Scalar {
            continue;
        }
        let mut a = p.workspace64(b).unwrap();
        let mut m = p.mixed64_with_backend(b).unwrap();
        let (v, g, h) = m.hvp(w.x, w.d).unwrap();
        let e = errors(w.v, w.g, w.h, v, g, h);
        assert!(
            e.into_iter().fold(0., f64::max) < 1e-8,
            "{storage} {} {} {e:?}",
            w.model,
            w.n
        );
        let gt = median(
            || {
                black_box(a.gradient(black_box(w.x)).unwrap());
            },
            w.passes,
        );
        let ht = median(
            || {
                black_box(m.hvp(black_box(w.x), black_box(w.d)).unwrap());
            },
            w.passes,
        );
        print_result(
            w,
            storage,
            blocked,
            b,
            64,
            gt,
            ht,
            p.constant_bytes(),
            a.buffer_bytes(),
            m.buffer_bytes(),
            e,
        );
        let mut a = p.workspace32(b).unwrap();
        let mut m = p.mixed32_with_backend(b).unwrap();
        let (v, g, h) = m.hvp(w.x, w.d).unwrap();
        let e = errors(w.v, w.g, w.h, v, g, h);
        assert!(
            e.into_iter().fold(0., f64::max) < 0.02,
            "{storage} {} {} {e:?}",
            w.model,
            w.n
        );
        let gt = median(
            || {
                black_box(a.gradient(black_box(w.x)).unwrap());
            },
            w.passes,
        );
        let ht = median(
            || {
                black_box(m.hvp(black_box(w.x), black_box(w.d)).unwrap());
            },
            w.passes,
        );
        print_result(
            w,
            storage,
            blocked,
            b,
            32,
            gt,
            ht,
            p.constant_bytes(),
            a.buffer_bytes(),
            m.buffer_bytes(),
            e,
        );
    }
}
fn main() {
    println!("model,n,storage,blocked,backend,compute_bits,gradient_us,hvp_us,fixed_bytes,gradient_workspace_bytes,hvp_workspace_bytes,scaled_value_error,scaled_gradient_error,scaled_hvp_error");
    for family in [
        Family::NormalLogScale,
        Family::BernoulliLogit,
        Family::PoissonLog,
    ] {
        for n in [100, 1000, 5000, 50000] {
            let x = (0..4 * n)
                .map(|i| ((i * 97 + i / 4 * 13) % 127) as f64 / 128. - 0.5)
                .collect::<Vec<_>>();
            let y = (0..n)
                .map(|i| match family {
                    Family::NormalLogScale => (i % 11) as f64 / 8.,
                    Family::BernoulliLogit => (i % 2) as f64,
                    Family::PoissonLog => (i % 7) as f64,
                })
                .collect::<Vec<_>>();
            let inputs = [
                Input {
                    shape: Shape::Vector(4),
                    active: true,
                },
                Input {
                    shape: Shape::Scalar,
                    active: true,
                },
            ];
            let ops = [Op::Glm {
                family,
                input: 0,
                log_scale: (family == Family::NormalLogScale).then_some(1),
                rows: n,
                matrix: &x,
                y: &y,
            }];
            let make = || Plan::prepare(&inputs, &ops, 2, true).unwrap();
            let reference = make();
            let theta = [0.125, -0.25, 0.375, -0.125, 0.25];
            let direction = [0.25, 0.125, -0.25, 0.375, -0.125];
            let mut r = reference.mixed_workspace();
            let (v, g, h) = r.hvp(&theta, &direction).unwrap();
            let w = Work {
                model: match family {
                    Family::NormalLogScale => "normal",
                    Family::BernoulliLogit => "bernoulli",
                    Family::PoissonLog => "poisson",
                },
                n,
                x: &theta,
                d: &direction,
                v,
                g,
                h,
                passes: (65536 / n).clamp(16, 512),
            };
            for blocked in [false, true] {
                let a = make();
                let a = if blocked {
                    a.with_blocked_glm().with_blocked_logit()
                } else {
                    a
                };
                for b in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512]
                    .into_iter()
                    .filter(|b| b.available())
                {
                    if !blocked && b != SimdBackend::Scalar {
                        continue;
                    }
                    let mut g = a.workspace_with_backend(b).unwrap();
                    let mut h = a
                        .mixed_workspace_with_logit_kernel(
                            b,
                            axiomad_v2::v4_bulk::LogitKernel::Reference,
                        )
                        .unwrap();
                    let (v, gg, hh) = h.hvp(w.x, w.d).unwrap();
                    let e = errors(w.v, w.g, w.h, v, gg, hh);
                    let gt = median(
                        || {
                            black_box(g.gradient(black_box(w.x)).unwrap());
                        },
                        w.passes,
                    );
                    let ht = median(
                        || {
                            black_box(h.hvp(black_box(w.x), black_box(w.d)).unwrap());
                        },
                        w.passes,
                    );
                    print_result(
                        &w,
                        "f64",
                        blocked,
                        b,
                        64,
                        gt,
                        ht,
                        a.constant_bytes(),
                        g.buffer_bytes(),
                        h.buffer_bytes(),
                        e,
                    );
                }
                compact(
                    &w,
                    "f32",
                    make().into_float32(StoragePolicy::Exact).unwrap(),
                    blocked,
                );
                compact(
                    &w,
                    "f16",
                    make().into_float16(StoragePolicy::Exact).unwrap(),
                    blocked,
                );
                compact(
                    &w,
                    "bf16",
                    make().into_bfloat16(StoragePolicy::Exact).unwrap(),
                    blocked,
                );
            }
        }
    }
}
