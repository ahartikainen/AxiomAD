//! Independent rational oracle fixture for the outward storage guard.
use axiomad_v2::v4_bulk::{BFloat16, Binary16, StorageTolerance};

fn main() {
    println!("original,candidate,absolute,relative,accepted");
    let mut random = 0xc049b56e7eb23283u64;
    let mut next = || {
        random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
        random
    };
    let mut inputs = vec![
        0.,
        -0.,
        0.1,
        -0.1,
        1.,
        -1.,
        f64::MAX,
        -f64::MAX,
        f64::MIN_POSITIVE,
        f64::from_bits(1),
        -f64::from_bits(1),
        65504.,
        65520.,
        2f64.powi(-25),
        2f64.powi(-134),
        2f64.powi(-150),
    ];
    for _ in 0..2048 {
        let x = f64::from_bits(next());
        if x.is_finite() {
            inputs.push(x);
        }
    }
    for x in inputs {
        let mut candidates = vec![x, -x, 0., -0.];
        if let Some(y) = Binary16::from_f64(x) {
            candidates.push(f64::from(y));
        }
        if let Some(y) = BFloat16::from_f64(x) {
            candidates.push(f64::from(y));
        }
        if (x as f32).is_finite() {
            candidates.push(f64::from(x as f32));
        }
        for y in candidates {
            let diff = (x - y).abs();
            for (absolute, relative) in [
                (0., 0.),
                (0., 1e-3),
                (1e-6, 1e-4),
                (diff, 0.),
                (f64::MAX, f64::MAX),
            ] {
                let accepted = StorageTolerance { absolute, relative }.admits(x, y);
                println!(
                    "{:016x},{:016x},{:016x},{:016x},{}",
                    x.to_bits(),
                    y.to_bits(),
                    absolute.to_bits(),
                    relative.to_bits(),
                    u8::from(accepted)
                );
            }
        }
    }
}
