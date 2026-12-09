//! Exercise the real opt-in certified public workspace, including rejection.
use axiomad_v2::v4_bulk::{
    AbsoluteTolerance, CertifiedPlan, ErrorRadius, Input, LeanVerifier, Op, Shape,
};
use axiomad_v2::v4_special::SpecialFunction;
use std::io::{self, BufRead};

fn next(it: &mut impl Iterator<Item = u64>) -> Result<u64, &'static str> {
    it.next().ok_or("truncated request")
}
fn size(it: &mut impl Iterator<Item = u64>) -> Result<usize, &'static str> {
    let n = usize::try_from(next(it)?).map_err(|_| "oversized index")?;
    if n > 1_000_000 {
        return Err("oversized request");
    }
    Ok(n)
}
fn shape(it: &mut impl Iterator<Item = u64>) -> Result<(Shape, usize), &'static str> {
    let tag = next(it)?;
    let width = size(it)?;
    match (tag, width) {
        (0, 1) => Ok((Shape::Scalar, 1)),
        (1, w) if w > 0 => Ok((Shape::Vector(w), w)),
        _ => Err("invalid shape"),
    }
}
fn words(it: &mut impl Iterator<Item = u64>, n: usize) -> Result<Vec<f64>, &'static str> {
    (0..n).map(|_| next(it).map(f64::from_bits)).collect()
}
fn evaluate(
    verifier: &LeanVerifier,
    mut it: impl Iterator<Item = u64>,
) -> Result<(Vec<u64>, Vec<ErrorRadius>), &'static str> {
    let mode = next(&mut it)?;
    let tolerance = AbsoluteTolerance::new(next(&mut it)?, next(&mut it)?)?;
    let ni = size(&mut it)?;
    let nl = size(&mut it)?;
    let no = size(&mut it)?;
    let output = size(&mut it)?;
    let reuse = match next(&mut it)? {
        0 => false,
        1 => true,
        _ => return Err("invalid reuse flag"),
    };
    let mut inputs = Vec::new();
    let mut values = Vec::new();
    let mut direction = Vec::new();
    for _ in 0..ni {
        let (shape, width) = shape(&mut it)?;
        let active = match next(&mut it)? {
            0 => false,
            1 => true,
            _ => return Err("invalid active flag"),
        };
        inputs.push(Input { shape, active });
        values.extend(words(&mut it, width)?);
        if active {
            direction.extend(words(&mut it, width)?);
        }
    }
    let mut literals = Vec::new();
    for _ in 0..nl {
        let (s, width) = shape(&mut it)?;
        literals.push((s, words(&mut it, width)?));
    }
    let mut ops = Vec::new();
    for _ in 0..no {
        let tag = next(&mut it)?;
        let a = size(&mut it)?;
        let b = size(&mut it)?;
        ops.push(match tag {
            0 => {
                let (s, data) = literals.get(a).ok_or("invalid literal")?;
                Op::Constant(*s, data)
            }
            1 => Op::Add(a, b),
            2 => Op::Sub(a, b),
            3 => Op::Mul(a, b),
            4 => Op::Scale(a, b),
            5 => Op::Sum(a),
            6..=11 => Op::Special {
                input: a,
                function: [
                    SpecialFunction::Neg,
                    SpecialFunction::Square,
                    SpecialFunction::Reciprocal,
                    SpecialFunction::Divide,
                    SpecialFunction::Sqrt,
                    SpecialFunction::Fma,
                ][(tag - 6) as usize],
            },
            _ => return Err("unsupported op"),
        });
    }
    if it.next().is_some() {
        return Err("trailing fields");
    }
    let plan = CertifiedPlan::prepare(&inputs, &ops, output, reuse)?;
    let mut workspace = plan.workspace(verifier)?;
    if mode == 1 {
        let result = workspace.gradient(&values, tolerance)?;
        let words: Vec<_> = std::iter::once(result.value().to_bits())
            .chain(result.gradient().iter().map(|x| x.to_bits()))
            .collect();
        if words != result.words() {
            return Err("gradient word binding failed");
        }
        return Ok((result.words().to_vec(), result.radii().to_vec()));
    }
    if mode == 2 {
        // A rejected call may not poison a subsequent certified call.
        if workspace
            .hvp(&values, &direction, AbsoluteTolerance::new(0, 1)?)
            .is_ok()
        {
            return Err("expected first call to reject");
        }
    } else if mode != 0 {
        return Err("unknown mode");
    }
    let result = workspace.hvp(&values, &direction, tolerance)?;
    let words: Vec<_> = std::iter::once(result.value().to_bits())
        .chain(
            result
                .gradient()
                .iter()
                .chain(result.product())
                .map(|x| x.to_bits()),
        )
        .collect();
    if words != result.words() {
        return Err("HVP word binding failed");
    }
    Ok((result.words().to_vec(), result.radii().to_vec()))
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let verifier = LeanVerifier::new(
        std::env::var_os("AXIOMAD_LEAN").ok_or("missing AXIOMAD_LEAN")?,
        std::env::var_os("AXIOMAD_CERT_ADAPTER").ok_or("missing AXIOMAD_CERT_ADAPTER")?,
        &std::env::var_os("LEAN_PATH").ok_or("missing LEAN_PATH")?,
        std::time::Duration::from_millis(
            std::env::var("AXIOMAD_CERT_TIMEOUT_MS")
                .unwrap_or_else(|_| "120000".into())
                .parse()?,
        ),
    )?;
    for line in io::stdin().lock().lines() {
        let line = line?;
        let fields = line
            .split_whitespace()
            .map(str::parse::<u64>)
            .collect::<Result<Vec<_>, _>>()?;
        match evaluate(&verifier, fields.into_iter()) {
            Ok((words, radii)) => {
                print!("1 {}", words.len());
                for w in words {
                    print!(" {w}");
                }
                for r in radii {
                    print!(" {} {}", r.numerator(), r.denominator());
                }
                println!();
            }
            Err(e) => {
                eprintln!("{e}");
                println!("0");
            }
        }
    }
    Ok(())
}
