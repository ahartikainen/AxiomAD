//! Emit exact bit words for independent fixed-data certificate verification.
use axiomad_v2::v4_bulk::{Input, Op, OptimizationOptions, Plan, Shape};
fn words(xs: &[f64]) -> Vec<u64> {
    xs.iter().map(|x| x.to_bits()).collect()
}
fn main() {
    for p in [1, 2, 4, 8] {
        for n in [37, 1000] {
            for dependent in [false, true] {
                let mut seed = (n + p) as u64;
                let mut draw = || {
                    seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                    ((seed >> 32) % 2001) as f64 / 1009. - 1.
                };
                let mut x = (0..n * p).map(|_| draw()).collect::<Vec<_>>();
                if dependent {
                    for row in x.chunks_exact_mut(p) {
                        row[p - 1] = row[0] * 2.;
                    }
                }
                let y = (0..n).map(|_| draw()).collect::<Vec<_>>();
                let op = Op::FixedNormal {
                    input: 0,
                    rows: n,
                    matrix: &x,
                    y: &y,
                };
                let (_, r) = Plan::prepare_optimized(
                    &[Input {
                        shape: Shape::Vector(p),
                        active: true,
                    }],
                    &[op],
                    1,
                    true,
                    OptimizationOptions {
                        normal_gram_tolerance: Some(1e-8),
                        ..Default::default()
                    },
                )
                .unwrap();
                let attempt = &r.compression[0];
                let f = attempt.factor.as_ref().expect("QR factor rejected");
                println!("{{\"rows\":{n},\"cols\":{p},\"bound_word\":{},\"matrix\":{:?},\"y\":{:?},\"factor_matrix\":{:?},\"factor_y\":{:?}}}",attempt.max_gram_error.unwrap().to_bits(),words(&x),words(&y),words(&f.matrix),words(&f.y));
            }
        }
    }
}
