//! Fixed-parameter-count density benchmark, not a Stan comparison.
use axiomad_v2::v4_probability::{Coordinates, Density, PreparedDensity};
use std::{hint::black_box, time::Instant};
fn median(mut f: impl FnMut(), passes: usize) -> f64 {
    f();
    let mut samples = [0.; 9];
    for s in &mut samples {
        let start = Instant::now();
        for _ in 0..passes {
            f();
        }
        *s = start.elapsed().as_secs_f64() * 1e6 / passes as f64;
    }
    samples.sort_by(f64::total_cmp);
    samples[4]
}
fn main() {
    println!("family,observations,prep_us,value_grad_hvp_us,prepared_bytes");
    for (name, family) in [
        ("gamma", Density::GammaShapeRate),
        ("beta", Density::BetaShapes),
    ] {
        for n in [100, 1000, 100000] {
            let y: Vec<_> = (0..n).map(|i| ((i % 1000) as f64 + 0.5) / 1000.).collect();
            let prep = median(
                || {
                    black_box(PreparedDensity::prepare(family, black_box(&y)).unwrap());
                },
                (100000 / n).max(1),
            );
            let p = PreparedDensity::prepare(family, &y).unwrap();
            let mut k = 0;
            let eval = median(
                || {
                    k = (k + 1) % 64;
                    let e = p
                        .evaluate(black_box([2. + k as f64 / 64., 3.]), Coordinates::Positive)
                        .unwrap();
                    black_box((e.value, e.gradient, e.hvp(black_box([0.3, -0.2])).unwrap()));
                },
                20000,
            );
            println!(
                "{name},{n},{prep:.6},{eval:.6},{}",
                std::mem::size_of::<PreparedDensity>()
            );
        }
    }
}
