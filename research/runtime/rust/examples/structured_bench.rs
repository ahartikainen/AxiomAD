//! Reproducible single-thread diagnostic benchmark. Same six result fields,
//! same prepared models, no process launches in measured execution. No Stan
//! comparison or universal speed claim; allocation is included in execution.
use axiomad_v2::{
    structured::{Policy, Prepared},
    Output, Prepared as Scalar,
};
use std::{hint::black_box, time::Instant};

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(f64::total_cmp);
    xs[xs.len() / 2]
}
fn elapsed<T>(mut f: impl FnMut() -> T) -> (T, f64) {
    let t = Instant::now();
    let x = black_box(f());
    (x, t.elapsed().as_secs_f64() * 1000.)
}
fn prep<T>(mut f: impl FnMut() -> T) -> (T, f64) {
    let mut ts = Vec::new();
    let mut result = None;
    for _ in 0..3 {
        let (p, t) = elapsed(&mut f);
        result = Some(p);
        ts.push(t);
    }
    (result.unwrap(), median(ts))
}
fn bench(mut f: impl FnMut() -> Output, repeats: usize) -> f64 {
    for _ in 0..4 {
        black_box(f());
    }
    median(
        (0..7)
            .map(|_| {
                let t = Instant::now();
                for _ in 0..repeats {
                    black_box(f());
                }
                t.elapsed().as_secs_f64() * 1e6 / repeats as f64
            })
            .collect(),
    )
}
fn model(n: usize, kind: &str) -> String {
    let mut c = Vec::new();
    let mut state = 123456789u64;
    for i in 0..n {
        for j in 0..n {
            let v = match kind {
                "dense" => {
                    state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                    ((state >> 32) % 23) as i64 - 11
                }
                "diagonal" => {
                    if i == j {
                        3
                    } else {
                        0
                    }
                }
                "sparse" => {
                    if j == i || j == (i + 7) % n || j == (i + 19) % n {
                        2
                    } else {
                        0
                    }
                }
                "rank2" => ((i % 5 + 1) * (j % 7 + 1) + (i % 3) * (j % 4)) as i64,
                "kronecker" => {
                    (if i / 12 == j / 12 { 3 } else { 1 }) * (if i % 12 == j % 12 { 5 } else { 2 })
                }
                "mixed" => {
                    if j < n - 4 {
                        ((i % 5 + 1) * (j % 7 + 1)) as i64
                    } else if j == n - 4 + i % 4 {
                        c.push("p:0,p:0,*".into());
                        continue;
                    } else {
                        0
                    }
                }
                _ => unreachable!(),
            };
            c.push(format!("l:{v}:1"));
        }
    }
    // Parameter vector is created from a one-component constant input.
    let parameters = (0..n)
        .map(|i| format!("p:{i}"))
        .collect::<Vec<_>>()
        .join(" ");
    format!("AXIOMAD 2\ninputs 0 {n} 1\nmat 0 {n} 1 {parameters}\nmat 0 {n} {n} {}\nunary 0 square\nsum 0\noutput 0",c.join(" "))
}
fn error(a: &Output, b: &Output) -> f64 {
    let mut mx = 0f64;
    for (a, b) in [
        (&a.value, &b.value),
        (&a.jvp, &b.jvp),
        (&a.gradient, &b.gradient),
        (&a.hvp, &b.hvp),
        (&a.input_gradient, &b.input_gradient),
        (&a.input_hvp, &b.input_hvp),
    ] {
        assert_eq!(a.len(), b.len());
        for (&x, &y) in a.iter().zip(b) {
            let e = (x - y).abs();
            assert!(e <= 1e-8 + 1e-9 * y.abs(), "benchmark mismatch: {x} {y}");
            mx = mx.max(e);
        }
    }
    mx
}
fn main() {
    println!("model,n,scalar_prep_ms,ordered_prep_ms,structured_prep_ms,scalar_us,ordered_us,structured_us,scalar_nodes,ordered_coefficients,structured_coefficients,ordered_terms,structured_terms,structured_slots,dense,diagonal,sparse,low_rank,kronecker,mixed_splits,max_abs_difference");
    for (kind, n) in [
        ("dense", 128),
        ("diagonal", 192),
        ("sparse", 192),
        ("rank2", 192),
        ("kronecker", 144),
        ("mixed", 160),
    ] {
        let text = model(n, kind);
        let (p0, t0) = prep(|| Scalar::prepare(black_box(&text), &[]).unwrap());
        let (p1, t1) = prep(|| Prepared::prepare(black_box(&text), &[], Policy::Ordered).unwrap());
        let (p2, t2) =
            prep(|| Prepared::prepare(black_box(&text), &[], Policy::Reassociate).unwrap());
        let x = (0..n)
            .map(|i| (i % 19) as f64 / 19. - 0.5)
            .collect::<Vec<_>>();
        let dx = (0..n)
            .map(|i| (i % 7) as f64 / 7. - 0.5)
            .collect::<Vec<_>>();
        let f0 = || {
            p0.run(black_box(&x), &[1.], black_box(&dx), &[1.], &[0.], &[0.])
                .unwrap()
        };
        let f1 = || {
            p1.run(black_box(&x), &[1.], black_box(&dx), &[1.], &[0.], &[0.])
                .unwrap()
        };
        let f2 = || {
            p2.run(black_box(&x), &[1.], black_box(&dx), &[1.], &[0.], &[0.])
                .unwrap()
        };
        let e = error(&f1(), &f0()).max(error(&f2(), &f0()));
        let q0 = bench(f0, 32);
        let q1 = bench(f1, 32);
        let q2 = bench(f2, 128);
        let a = p1.stats();
        let b = p2.stats();
        println!("{kind},{n},{t0:.6},{t1:.6},{t2:.6},{q0:.6},{q1:.6},{q2:.6},{},{},{},{},{},{},{},{},{},{},{},{},{e:.9e}",p0.node_count(),a.stored_coefficients,b.stored_coefficients,a.matvec_terms,b.matvec_terms,b.vector_slots,b.dense,b.diagonal,b.sparse,b.low_rank,b.kronecker,b.mixed_splits);
    }
}
