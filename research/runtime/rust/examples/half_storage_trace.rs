//! Raw-word trace for an independent rational decoder and RNE oracle.
use axiomad_v2::v4_bulk::{BFloat16, Binary16};
fn round(format: &str, x: f64) {
    let out = if format == "f16" {
        Binary16::from_f64(x).map(Binary16::to_bits)
    } else {
        BFloat16::from_f64(x).map(BFloat16::to_bits)
    };
    match out {
        Some(w) => println!("{format},round,{},{}", x.to_bits(), w),
        None => println!("{format},round,{},none", x.to_bits()),
    }
}
fn main() {
    println!("format,op,input,output");
    let mut rng = 0x9e3779b97f4a7c15u64;
    for (format, stop) in [("f16", 0x7c00u16), ("bf16", 0x7f80u16)] {
        let widen = |w| {
            if format == "f16" {
                Binary16::from_bits(w).to_f64()
            } else {
                BFloat16::from_bits(w).to_f64()
            }
        };
        for word in 0..=u16::MAX {
            println!("{format},decode,{word},{}", widen(word).to_bits());
        }
        for word in (0..stop).step_by(127).chain([stop - 1]) {
            let lo = widen(word);
            let hi = if word + 1 == stop {
                lo + (lo - widen(word - 1))
            } else {
                widen(word + 1)
            };
            let m = (lo + hi) * 0.5;
            for x in [
                f64::from_bits(m.to_bits() - 1),
                m,
                f64::from_bits(m.to_bits() + 1),
            ] {
                round(format, x);
                round(format, -x);
            }
        }
        for _ in 0..20000 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            // Half the probes span arbitrary binary64 encodings; half
            // concentrate exponents around the finite half-format ranges.
            let w = if rng & 1 == 0 {
                rng
            } else {
                (rng & 0x800f_ffff_ffff_ffff) | (((rng >> 32) % 320 + 850) << 52)
            };
            round(format, f64::from_bits(w));
        }
        for x in [
            0.,
            -0.,
            f64::MAX,
            -f64::MAX,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            f64::from_bits(1),
        ] {
            round(format, x);
        }
    }
}
