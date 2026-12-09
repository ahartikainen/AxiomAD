//! Untrusted observed-word producer for the independent shaped proof harness.
//! Uses the actual public Plan/CheckedWorkspace, not a surrogate AD evaluator.
use axiomad_v2::v4_bulk::{Input, Op, Plan, Shape};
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
fn evaluate(mut it: impl Iterator<Item = u64>) -> Result<Vec<u64>, &'static str> {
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
    let plan = Plan::prepare(&inputs, &ops, output, reuse)?;
    let mut workspace = plan.checked_workspace()?;
    let (value, g, h) = workspace.hvp(&values, &direction)?;
    Ok(std::iter::once(value.to_bits())
        .chain(g.iter().chain(h).map(|x| x.to_bits()))
        .collect())
}
fn main() -> Result<(), Box<dyn std::error::Error>> {
    for line in io::stdin().lock().lines() {
        let line = line?;
        let fields = line
            .split_whitespace()
            .map(str::parse::<u64>)
            .collect::<Result<Vec<_>, _>>()?;
        match evaluate(fields.into_iter()) {
            Ok(v) => println!(
                "1 {}",
                v.iter().map(u64::to_string).collect::<Vec<_>>().join(" ")
            ),
            Err(_) => println!("0"),
        }
    }
    Ok(())
}
