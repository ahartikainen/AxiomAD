//! Explicit normal vs primitive V3 parameter-gradient, in one native process.
//! No Stan runtime here; this is a diagnostic of fusion and register traffic.
use axiomad_v2::fused_normal::Normal;
use axiomad_v2::structured::{GradientWorkspace, Policy, Prepared};
use std::{hint::black_box, time::Instant};

fn measure(mut f: impl FnMut(), reps: usize) -> f64 {
    for _ in 0..5 {
        f();
    }
    let mut samples = [0.; 7];
    for s in &mut samples {
        let t = Instant::now();
        for _ in 0..reps {
            f();
        }
        *s = t.elapsed().as_secs_f64() * 1e6 / reps as f64;
    }
    samples.sort_by(f64::total_cmp);
    samples[3]
}

fn main() {
    println!("n,primitive_us,fused_us,ratio,vector_slots");
    for n in [12, 100, 1000, 5000, 20000] {
        let y: Vec<f64> = (0..n).map(|i| (i % 31) as f64 / 8. - 2.).collect();
        // Inputs are the fixed observation vector and a synthetic scalar 1.
        // Register depths are most-recent-first. Parameter coordinates are
        // mu and sigma, not unconstrained log(sigma). Proportional target.
        let wire = format!(
            "AXIOMAD 3\ninputs 0 2 1 {n}\nmat 0 1 1 p:0\nbroadcast 0 {n}\nunary 0 neg\nadd 0 4\nmat 4 1 1 p:1\nunary 0 inv\nbroadcast 0 {n}\nmul 0 3\nunary 0 square\nsum 0\nmat 0 1 1 l:-1:2\nunary 6 log\nmat 0 1 1 l:-{n}:1\nadd 0 2\noutput 0"
        );
        let p = Prepared::prepare(&wire, &[], Policy::Ordered).unwrap();
        // Input shape order is [1,n], stored in the same order.
        let mut input = vec![1.];
        input.extend_from_slice(&y);
        let mut w = GradientWorkspace::default();
        let theta = [0.25, 1.5];
        let (want, wg) = p.gradient_with_workspace(&mut w, &theta, &input).unwrap();
        let normal = Normal {
            y: &y,
            mu: &theta[..1],
            sigma: &theta[1..],
            log_scale: true,
            constant: false,
        };
        let mut gm = [0.];
        let mut gs = [0.];
        let got = normal.value_gradient([&mut [], &mut gm, &mut gs]).unwrap();
        for (a, b) in [(got, want), (gm[0], wg[0]), (gs[0], wg[1])] {
            assert!((a - b).abs() <= 1e-8 + 1e-10 * b.abs(), "{a} != {b}");
        }
        let reps = (100_000 / n).max(10);
        let primitive = measure(
            || {
                black_box(
                    p.gradient_with_workspace(&mut w, black_box(&theta), &input)
                        .unwrap(),
                );
            },
            reps,
        );
        let fused = measure(
            || {
                black_box(
                    black_box(normal)
                        .value_gradient([&mut [], &mut gm, &mut gs])
                        .unwrap(),
                );
                black_box((gm, gs));
            },
            reps,
        );
        println!(
            "{n},{primitive:.4},{fused:.4},{:.4},{}",
            primitive / fused,
            p.stats().vector_slots
        );
    }
}
