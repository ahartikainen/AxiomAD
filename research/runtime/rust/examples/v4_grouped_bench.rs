//! Paired benchmark: exact data grouping versus the direct scalar-libm target.
use axiomad_v2::v4_bulk::{Family, Input, Op, Plan, Shape};
use std::{hint::black_box, time::Instant};
const P: usize = 4;
const POINTS: usize = 32;
const REPEATS: usize = 7;
fn close(a: f64, b: f64) {
    assert!((a - b).abs() <= 1e-8 + 1e-10 * b.abs(), "{a} != {b}");
}
fn main() {
    println!("family,rows,groups,prepare_direct_us,prepare_grouped_us,direct_gradient_us,grouped_gradient_us,direct_hvp_us,grouped_hvp_us,direct_data_bytes,grouped_data_bytes,points,repeats");
    for (name, family) in [
        ("bernoulli_logit", Family::BernoulliLogit),
        ("poisson_log", Family::PoissonLog),
    ] {
        for rows in [1000, 10000, 100000] {
            let matrix = (0..rows)
                .flat_map(|i| {
                    let k = i % 64;
                    [
                        1.,
                        (k % 4) as f64 / 4.,
                        ((k / 4) % 4) as f64 / 4.,
                        (k / 16) as f64 / 4.,
                    ]
                })
                .collect::<Vec<_>>();
            // Every predictor can have different responses across repetitions.
            let y = (0..rows)
                .map(|i| {
                    if family == Family::BernoulliLogit {
                        ((i / 64 + i) % 2) as f64
                    } else {
                        (i % 7) as f64
                    }
                })
                .collect::<Vec<_>>();
            let inputs = [Input {
                shape: Shape::Vector(P),
                active: true,
            }];
            let ops = [Op::Glm {
                family,
                input: 0,
                log_scale: None,
                rows,
                matrix: &matrix,
                y: &y,
            }];
            let t = Instant::now();
            let a = Plan::prepare(&inputs, &ops, 1, true).unwrap();
            let ta = t.elapsed().as_secs_f64() * 1e6;
            let t = Instant::now();
            let (b, r) = Plan::prepare_grouped(&inputs, &ops, 1, true).unwrap();
            let tb = t.elapsed().as_secs_f64() * 1e6;
            assert!(r[0].applied);
            assert_eq!(r[0].grouped_rows, 64);
            let points = (0..POINTS)
                .map(|i| {
                    std::array::from_fn::<_, P, _>(|j| ((i * 11 + j * 7) % 29) as f64 / 29. - 0.5)
                })
                .collect::<Vec<_>>();
            let dir = [0.1, -0.5, 0.3, 1.];
            let (mut w, mut q) = (a.workspace(), b.workspace());
            let (mut h, mut k) = (a.mixed_workspace(), b.mixed_workspace());
            for x in &points {
                let (v, g) = w.gradient(x).unwrap();
                let (z, gg) = q.gradient(x).unwrap();
                close(v, z);
                for j in 0..P {
                    close(g[j], gg[j]);
                }
                let (v, g, h) = h.hvp(x, &dir).unwrap();
                let (z, gg, hh) = k.hvp(x, &dir).unwrap();
                close(v, z);
                for j in 0..P {
                    close(g[j], gg[j]);
                    close(h[j], hh[j]);
                }
            }
            // Rotate timing order and amortize the compressed evaluation.
            let f: [&mut dyn FnMut(); 4] = [
                &mut || {
                    for x in &points {
                        black_box(w.gradient(black_box(x)).unwrap());
                    }
                },
                &mut || {
                    for _ in 0..16 {
                        for x in &points {
                            black_box(q.gradient(black_box(x)).unwrap());
                        }
                    }
                },
                &mut || {
                    for x in &points {
                        black_box(h.hvp(black_box(x), &dir).unwrap());
                    }
                },
                &mut || {
                    for _ in 0..16 {
                        for x in &points {
                            black_box(k.hvp(black_box(x), &dir).unwrap());
                        }
                    }
                },
            ];
            let mut times: [Vec<f64>; 4] = std::array::from_fn(|_| Vec::with_capacity(REPEATS));
            for rep in 0..REPEATS {
                for j in 0..4 {
                    let i = (rep + j) % 4;
                    let t = Instant::now();
                    f[i]();
                    times[i].push(
                        t.elapsed().as_secs_f64() * 1e6
                            / (POINTS * if i % 2 == 1 { 16 } else { 1 }) as f64,
                    );
                }
            }
            let med = times.each_mut().map(|t| {
                t.sort_by(f64::total_cmp);
                t[REPEATS / 2]
            });
            println!(
                "{name},{rows},{},{ta:.4},{tb:.4},{:.4},{:.4},{:.4},{:.4},{},{},{POINTS},{REPEATS}",
                r[0].grouped_rows,
                med[0],
                med[1],
                med[2],
                med[3],
                a.constant_bytes(),
                b.constant_bytes()
            );
        }
    }
}
