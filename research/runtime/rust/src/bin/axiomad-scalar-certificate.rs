//! Line-oriented raw-word certificate probe for independent numerical oracles.
use axiomad_v2::{verify_scalar_candidate, CheckedScalarOp};
use std::io::{self, BufRead, Write};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let stdout = io::stdout();
    let mut output = io::BufWriter::new(stdout.lock());
    let operations = [
        CheckedScalarOp::Neg,
        CheckedScalarOp::Square,
        CheckedScalarOp::Reciprocal,
        CheckedScalarOp::Add,
        CheckedScalarOp::Sub,
        CheckedScalarOp::Mul,
        CheckedScalarOp::Div,
        CheckedScalarOp::Sqrt,
        CheckedScalarOp::Fma,
    ];
    for line in io::stdin().lock().lines() {
        let line = line?;
        let fields = line
            .split_whitespace()
            .map(str::parse::<u64>)
            .collect::<Result<Vec<_>, _>>()?;
        let [op, a, b, c, out] = fields.as_slice() else {
            return Err("expected five decimal integers".into());
        };
        let ok = usize::try_from(*op)
            .ok()
            .and_then(|op| operations.get(op))
            .is_some_and(|op| verify_scalar_candidate(*op, *a, *b, *c, *out).is_ok());
        writeln!(output, "{}", u8::from(ok))?;
    }
    output.flush()?;
    Ok(())
}
