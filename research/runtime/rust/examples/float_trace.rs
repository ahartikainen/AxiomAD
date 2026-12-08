//! Deterministic machine-operation probes; deliberately not an AD benchmark.
//! Each row contains exact input/output bit words. No decimal round trip.
use std::hint::black_box;
use std::io::{self, BufWriter, Write};

fn next(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *state
}

fn finite32(w: u32) -> u32 {
    if w & 0x7f80_0000 == 0x7f80_0000 {
        w ^ 0x0080_0000
    } else {
        w
    }
}
fn finite64(w: u64) -> u64 {
    if w & 0x7ff0_0000_0000_0000 == 0x7ff0_0000_0000_0000 {
        w ^ 0x0010_0000_0000_0000
    } else {
        w
    }
}

fn probe32(out: &mut impl Write, a: u32, b: u32, c: u32) -> io::Result<()> {
    let (x, y, z) = (
        black_box(f32::from_bits(a)),
        black_box(f32::from_bits(b)),
        black_box(f32::from_bits(c)),
    );
    for (op, r) in [
        ("add", x + y),
        ("sub", x - y),
        ("mul", x * y),
        ("div", x / y),
        ("fma", x.mul_add(y, z)),
        ("sqrt", x.sqrt()),
    ] {
        writeln!(out, "32,{op},{a},{b},{c},{}", r.to_bits())?;
    }
    writeln!(out, "32,cast64,{a},0,0,{}", (x as f64).to_bits())
}

fn probe64(out: &mut impl Write, a: u64, b: u64, c: u64) -> io::Result<()> {
    let (x, y, z) = (
        black_box(f64::from_bits(a)),
        black_box(f64::from_bits(b)),
        black_box(f64::from_bits(c)),
    );
    for (op, r) in [
        ("add", x + y),
        ("sub", x - y),
        ("mul", x * y),
        ("div", x / y),
        ("fma", x.mul_add(y, z)),
        ("sqrt", x.sqrt()),
    ] {
        writeln!(out, "64,{op},{a},{b},{c},{}", r.to_bits())?;
    }
    writeln!(out, "64,cast32,{a},0,0,{}", (x as f32).to_bits())
}

fn main() -> io::Result<()> {
    let mut out = BufWriter::new(io::stdout().lock());
    writeln!(out, "bits,op,a,b,c,out")?;
    let edge32: [u32; 14] = [
        0,
        0x8000_0000,
        1,
        0x8000_0001,
        0x007f_ffff,
        0x0080_0000,
        0x3f00_0000,
        0x3f80_0000,
        0x3f80_0001,
        0xbf80_0000,
        0x4000_0000,
        0x3380_0000,
        0x7f7f_ffff,
        0xff7f_ffff,
    ];
    let edge64: [u64; 14] = [
        0,
        0x8000_0000_0000_0000,
        1,
        0x8000_0000_0000_0001,
        0x000f_ffff_ffff_ffff,
        0x0010_0000_0000_0000,
        0x3fe0_0000_0000_0000,
        0x3ff0_0000_0000_0000,
        0x3ff0_0000_0000_0001,
        0xbff0_0000_0000_0000,
        0x4000_0000_0000_0000,
        0x3ca0_0000_0000_0000,
        0x7fef_ffff_ffff_ffff,
        0xffef_ffff_ffff_ffff,
    ];
    // All pairs of edge values, with a rotating third FMA operand.
    for (i, &a) in edge32.iter().enumerate() {
        for (j, &b) in edge32.iter().enumerate() {
            probe32(&mut out, a, b, edge32[(i + j) % edge32.len()])?;
            probe64(
                &mut out,
                edge64[i],
                edge64[j],
                edge64[(i + j) % edge64.len()],
            )?;
        }
    }
    let mut state = 0x8c19_a0df_1c43_55d9;
    for _ in 0..1024 {
        let a = next(&mut state);
        let b = next(&mut state);
        let c = next(&mut state);
        probe32(
            &mut out,
            finite32((a >> 32) as u32),
            finite32((b >> 32) as u32),
            finite32((c >> 32) as u32),
        )?;
        probe64(&mut out, finite64(a), finite64(b), finite64(c))?;
    }
    out.flush()
}
