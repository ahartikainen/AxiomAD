//! Opt-in graph-certified arithmetic results. Unlike `CheckedWorkspace`,
//! this API does not expose a native result until an independent exact-rational
//! Lean gate has admitted the entire public request and all returned words.
//!
//! The trusted installation (Lean, audited modules and adapter, operating
//! system/process transport and f64 bit reinterpretation) must be controlled by
//! the application. This is not a sandbox for an arbitrary verifier program.
use super::{CheckedWorkspace, Input, Op, Plan, Result, Shape, SpecialFunction};
use crate::native_guards::{release_certified_words, CertificateReceipt, ReceiptProvider};
use std::ffi::OsStr;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

// The standalone source is also the input to the pinned extraction audit.
#[rustfmt::skip]
#[path = "certified_wire/candidate_decimal_bytes.rs"]
mod decimal_bytes;
#[path = "certified_wire/group_words.rs"]
mod group_words;
use decimal_bytes::{canonical_decimal_bytes, decode_decimal_u64};
use group_words::{append_group, append_words};

const MAX_COORDINATES: usize = 24;
const MAX_OPS: usize = 12;
const MAX_PACKET_WORDS: usize = 256;
const MAX_RECEIPT_BYTES: usize = 1024 * 1024;

/// The exact nonnegative absolute tolerance, in real units, applies separately
/// to every returned value, gradient and HVP coordinate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AbsoluteTolerance {
    numerator: u64,
    denominator: u64,
}
impl AbsoluteTolerance {
    pub fn new(numerator: u64, denominator: u64) -> Result<Self> {
        if denominator == 0 {
            return Err("zero tolerance denominator");
        }
        Ok(Self {
            numerator,
            denominator,
        })
    }
}

/// Nonnegative exact rational radius. Decimal strings avoid overflow or
/// loss of accuracy when the denominator contains thousands of bits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ErrorRadius {
    numerator: String,
    denominator: String,
}
impl ErrorRadius {
    pub fn numerator(&self) -> &str {
        &self.numerator
    }
    pub fn denominator(&self) -> &str {
        &self.denominator
    }
}

/// Explicit configuration of a TRUSTED, pinned Lean verifier installation.
/// No search through PATH, shell, Python candidate generator or fallback.
/// Callers must deploy the audited adapter and the matching compiled proof
/// modules; a substituted executable or .olean is outside the guarantee.
#[derive(Clone, Debug)]
pub struct LeanVerifier {
    lean: PathBuf,
    adapter: PathBuf,
    lean_path: std::ffi::OsString,
    timeout: Duration,
}
impl LeanVerifier {
    pub fn new(
        lean: impl AsRef<Path>,
        adapter: impl AsRef<Path>,
        lean_path: &OsStr,
        timeout: Duration,
    ) -> Result<Self> {
        fn file(path: &Path) -> Result<PathBuf> {
            if !path.is_absolute() {
                return Err("verifier path must be absolute");
            }
            let path = path
                .canonicalize()
                .map_err(|_| "verifier path unavailable")?;
            if !path.is_file() {
                return Err("verifier path must name a file");
            }
            Ok(path)
        }
        if timeout.is_zero() || timeout > Duration::from_secs(600) {
            return Err("invalid verifier timeout");
        }
        let directories: Vec<_> = std::env::split_paths(lean_path)
            .map(|p| {
                if !p.is_absolute() {
                    return Err("LEAN_PATH entries must be absolute");
                }
                let p = p
                    .canonicalize()
                    .map_err(|_| "LEAN_PATH entry unavailable")?;
                if !p.is_dir() {
                    return Err("LEAN_PATH entry must be a directory");
                }
                Ok(p)
            })
            .collect::<Result<_>>()?;
        if directories.is_empty() {
            return Err("empty LEAN_PATH");
        }
        let lean_path = std::env::join_paths(directories).map_err(|_| "invalid LEAN_PATH")?;
        Ok(Self {
            lean: file(lean.as_ref())?,
            adapter: file(adapter.as_ref())?,
            lean_path,
            timeout,
        })
    }

    fn verify(&self, packet: &[u64]) -> Result<CertificateReceipt<ErrorRadius>> {
        let mut line = packet
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(" ");
        line.push('\n');
        // Bounded input/output, no shell and no persistent files containing
        // private input/direction words. No output is exposed on any error.
        if packet.len() > MAX_PACKET_WORDS || line.len() > 8192 {
            return Err("certificate packet limit");
        }
        let mut child = Command::new(&self.lean)
            .args(["-j1", "-DwarningAsError=true", "--run"])
            .arg(&self.adapter)
            .env("LEAN_PATH", &self.lean_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|_| "verifier start failed")?;
        // Both pipes are drained independently, including when a verifier
        // fails before reading the entire request. The trusted adapter does
        // not fork or hand the pipe handles to other processes.
        let mut stdin = child.stdin.take().expect("piped stdin");
        let stdout = child.stdout.take().expect("piped stdout");
        let writer = thread::spawn(move || stdin.write_all(line.as_bytes()));
        let reader = thread::spawn(move || {
            let mut data = Vec::new();
            stdout
                .take((MAX_RECEIPT_BYTES + 1) as u64)
                .read_to_end(&mut data)?;
            Ok::<_, std::io::Error>(data)
        });
        let start = Instant::now();
        let status = loop {
            match child.try_wait() {
                Ok(Some(status)) => break Ok(status),
                Ok(None) if start.elapsed() < self.timeout => {
                    thread::sleep(Duration::from_millis(5))
                }
                Ok(None) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break Err("verifier timeout");
                }
                Err(_) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break Err("verifier wait failed");
                }
            }
        };
        let written = writer.join().map_err(|_| "verifier writer failed")?;
        let response = reader.join().map_err(|_| "verifier reader failed")?;
        if !status?.success() {
            return Err("verifier rejected result");
        }
        written.map_err(|_| "verifier request failed")?;
        let response = response.map_err(|_| "verifier response failed")?;
        parse_receipt(packet, &response)
    }
}

impl ReceiptProvider<ErrorRadius> for LeanVerifier {
    fn certificate(&self, packet: &[u64]) -> Option<CertificateReceipt<ErrorRadius>> {
        self.verify(packet).ok()
    }
}

fn canonical_nat(s: &str) -> bool {
    canonical_decimal_bytes(s.as_bytes())
}
fn read_u64(it: &mut impl Iterator<Item = impl AsRef<str>>) -> Result<u64> {
    let tok = it.next().ok_or("truncated certificate receipt")?;
    let s = tok.as_ref();
    match decode_decimal_u64(s.as_bytes()) {
        Some(value) => Ok(value),
        None if !canonical_nat(s) => Err("noncanonical certificate integer"),
        None => Err("oversized certificate integer"),
    }
}
fn parse_receipt(packet: &[u64], response: &[u8]) -> Result<CertificateReceipt<ErrorRadius>> {
    if response.len() > MAX_RECEIPT_BYTES {
        return Err("certificate response limit");
    }
    let response = std::str::from_utf8(response).map_err(|_| "invalid certificate text")?;
    let response = response
        .strip_suffix('\n')
        .ok_or("unterminated certificate receipt")?;
    let response = response.strip_suffix('\r').unwrap_or(response);
    let mut fields = response.split(' ');
    if fields.next() != Some("AXIOMAD-CERT-1") {
        return Err("missing certificate acceptance marker");
    }
    let count = read_u64(&mut fields)?;
    if count != packet.len() as u64 {
        return Err("wrong certificate echo length");
    }
    let echo = (0..packet.len())
        .map(|_| read_u64(&mut fields))
        .collect::<Result<Vec<_>>>()?;
    let count = read_u64(&mut fields)?;
    if count == 0 || count > (1 + 2 * MAX_COORDINATES) as u64 {
        return Err("invalid certificate radius count");
    }
    let mut radii = Vec::with_capacity(count as usize);
    for _ in 0..count {
        let n = fields.next().ok_or("missing radius numerator")?;
        let d = fields.next().ok_or("missing radius denominator")?;
        if !canonical_nat(n) || !canonical_nat(d) || d == "0" {
            return Err("invalid certificate radius");
        }
        radii.push(ErrorRadius {
            numerator: n.to_owned(),
            denominator: d.to_owned(),
        });
    }
    if fields.next().is_some() {
        return Err("trailing certificate fields");
    }
    Ok(CertificateReceipt { echo, radii })
}

fn shape_code(shape: Shape) -> Result<(u64, usize)> {
    match shape {
        Shape::Scalar => Ok((0, 1)),
        Shape::Vector(n) if (1..=MAX_COORDINATES).contains(&n) => Ok((1, n)),
        _ => Err("certificate shape limit"),
    }
}

/// Owns both the actual native plan and the immutable PUBLIC request (before
/// any native plan optimizations, packing, or arena reuse).
pub struct CertifiedPlan {
    plan: Plan,
    inputs: Vec<Input>,
    literals: Vec<(Shape, Vec<u64>)>,
    ops: Vec<[u64; 3]>,
    output: usize,
    reuse: bool,
    input_elements: usize,
    active_elements: usize,
}
impl CertifiedPlan {
    pub fn prepare(inputs: &[Input], ops: &[Op<'_>], output: usize, reuse: bool) -> Result<Self> {
        if inputs.len() > MAX_COORDINATES || ops.len() > MAX_OPS {
            return Err("certificate graph limit");
        }
        let mut total = 0;
        let mut active_elements = 0;
        for input in inputs {
            let (_, width) = shape_code(input.shape)?;
            total += width;
            if input.active {
                active_elements += width;
            }
        }
        let input_elements = total;
        let mut literals = Vec::new();
        let mut rows = Vec::with_capacity(ops.len());
        for &op in ops {
            let row = match op {
                Op::Constant(shape, values) => {
                    let (_, width) = shape_code(shape)?;
                    if width != values.len() || values.iter().any(|x| !x.is_finite()) {
                        return Err("invalid certificate literal");
                    }
                    total += width;
                    let idx = literals.len() as u64;
                    literals.push((shape, values.iter().map(|x| x.to_bits()).collect()));
                    [0, idx, 0]
                }
                Op::Add(a, b) => [1, a as u64, b as u64],
                Op::Sub(a, b) => [2, a as u64, b as u64],
                Op::Mul(a, b) => [3, a as u64, b as u64],
                Op::Scale(a, b) => [4, a as u64, b as u64],
                Op::Sum(a) => [5, a as u64, 0],
                Op::Special { input, function } => {
                    let tag = match function {
                        SpecialFunction::Neg => 6,
                        SpecialFunction::Square => 7,
                        SpecialFunction::Reciprocal => 8,
                        SpecialFunction::Divide => 9,
                        SpecialFunction::Sqrt => 10,
                        SpecialFunction::Fma => 11,
                        _ => return Err("operation outside graph certificate scope"),
                    };
                    [tag, input as u64, 0]
                }
                _ => return Err("operation outside graph certificate scope"),
            };
            rows.push(row);
        }
        if total == 0 || total > MAX_COORDINATES {
            return Err("certificate coordinate limit");
        }
        let plan = Plan::prepare(inputs, ops, output, reuse)?;
        Ok(Self {
            plan,
            inputs: inputs.to_vec(),
            literals,
            ops: rows,
            output,
            reuse,
            input_elements,
            active_elements,
        })
    }

    pub fn workspace<'a>(&'a self, verifier: &'a LeanVerifier) -> Result<CertifiedWorkspace<'a>> {
        Ok(CertifiedWorkspace {
            descriptor: self,
            native: self.plan.checked_workspace()?,
            verifier,
        })
    }

    fn packet(
        &self,
        inputs: &[f64],
        direction: &[f64],
        tol: AbsoluteTolerance,
        observed: &[u64],
    ) -> Result<Vec<u64>> {
        if inputs.len() != self.input_elements
            || direction.len() != self.active_elements
            || observed.len() != 1 + 2 * self.active_elements
            || inputs.iter().chain(direction).any(|x| !x.is_finite())
        {
            return Err("invalid certificate input/direction/output dimensions or words");
        }
        let mut packet = vec![
            1,
            self.inputs.len() as u64,
            self.literals.len() as u64,
            self.ops.len() as u64,
            self.output as u64,
            u64::from(self.reuse),
            tol.numerator,
            tol.denominator,
        ];
        let (mut x, mut d) = (0, 0);
        for input in &self.inputs {
            let (tag, width) = shape_code(input.shape)?;
            let words: Vec<_> = inputs[x..x + width].iter().map(|v| v.to_bits()).collect();
            x += width;
            let directions: Vec<_> = if input.active {
                let words = direction[d..d + width]
                    .iter()
                    .map(|v| v.to_bits())
                    .collect();
                d += width;
                words
            } else {
                Vec::new()
            };
            if !append_group(&mut packet, tag, input.active, &words, &directions) {
                return Err("invalid certificate input group");
            }
        }
        for (shape, words) in &self.literals {
            let (tag, _) = shape_code(*shape)?;
            if !append_group(&mut packet, tag, false, words, &[]) {
                return Err("invalid certificate literal group");
            }
        }
        for row in &self.ops {
            if !append_words(&mut packet, row) {
                return Err("certificate packet limit");
            }
        }
        if !append_words(&mut packet, &[observed.len() as u64])
            || !append_words(&mut packet, observed)
        {
            return Err("certificate packet limit");
        }
        Ok(packet)
    }
}

/// Owned admitted value, gradient and HVP. Construction is private; only
/// `CertifiedWorkspace::hvp` can return this type. Radius order is value,
/// active gradient lanes, active HVP lanes.
#[derive(Debug)]
pub struct CertifiedHvp {
    value: f64,
    gradient: Vec<f64>,
    product: Vec<f64>,
    radii: Vec<ErrorRadius>,
}
impl CertifiedHvp {
    pub fn value(&self) -> f64 {
        self.value
    }
    pub fn gradient(&self) -> &[f64] {
        &self.gradient
    }
    pub fn product(&self) -> &[f64] {
        &self.product
    }
    pub fn radii(&self) -> &[ErrorRadius] {
        &self.radii
    }
}

/// Owned admitted value and gradient (the HVP gate uses zero direction).
#[derive(Debug)]
pub struct CertifiedGradient {
    value: f64,
    gradient: Vec<f64>,
    radii: Vec<ErrorRadius>,
}
impl CertifiedGradient {
    pub fn value(&self) -> f64 {
        self.value
    }
    pub fn gradient(&self) -> &[f64] {
        &self.gradient
    }
    pub fn radii(&self) -> &[ErrorRadius] {
        &self.radii
    }
}

pub struct CertifiedWorkspace<'a> {
    descriptor: &'a CertifiedPlan,
    native: CheckedWorkspace<'a>,
    verifier: &'a LeanVerifier,
}
impl CertifiedWorkspace<'_> {
    pub fn hvp(
        &mut self,
        inputs: &[f64],
        direction: &[f64],
        tolerance: AbsoluteTolerance,
    ) -> Result<CertifiedHvp> {
        if inputs.len() != self.descriptor.input_elements
            || direction.len() != self.descriptor.active_elements
            || inputs.iter().chain(direction).any(|x| !x.is_finite())
        {
            return Err("invalid certificate inputs or direction");
        }
        let (value, g, h) = self.native.hvp(inputs, direction)?;
        // Capture owned raw words once; the exact same vector is included in
        // the request and reconstructed into the result only after acceptance.
        let observed: Vec<_> = std::iter::once(value.to_bits())
            .chain(g.iter().chain(h).map(|x| x.to_bits()))
            .collect();
        let packet = self
            .descriptor
            .packet(inputs, direction, tolerance, &observed)?;
        let result = release_certified_words(self.verifier, &packet, observed)
            .ok_or("graph certificate unavailable, rejected or unbound")?;
        let observed = result.observed;
        let radii = result.radii;
        let n = self.descriptor.active_elements;
        Ok(CertifiedHvp {
            value: f64::from_bits(observed[0]),
            gradient: observed[1..1 + n]
                .iter()
                .map(|&w| f64::from_bits(w))
                .collect(),
            product: observed[1 + n..]
                .iter()
                .map(|&w| f64::from_bits(w))
                .collect(),
            radii,
        })
    }
    pub fn gradient(
        &mut self,
        inputs: &[f64],
        tolerance: AbsoluteTolerance,
    ) -> Result<CertifiedGradient> {
        let direction = vec![0.; self.descriptor.active_elements];
        let mut result = self.hvp(inputs, &direction, tolerance)?;
        result.radii.truncate(1 + self.descriptor.active_elements);
        Ok(CertifiedGradient {
            value: result.value,
            gradient: result.gradient,
            radii: result.radii,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TestProvider<'a>(&'a [u8]);
    impl ReceiptProvider<ErrorRadius> for TestProvider<'_> {
        fn certificate(&self, packet: &[u64]) -> Option<CertificateReceipt<ErrorRadius>> {
            parse_receipt(packet, self.0).ok()
        }
    }
    #[test]
    fn receipt_parser_rejects_all_unbound_or_malformed_responses() {
        let p = [1, 2, 3, 4];
        let w = [3, 4];
        let accept = "AXIOMAD-CERT-1 4 1 2 3 4 2 0 1 1 2\n";
        let release = |response: &[u8], words: &[u64]| {
            release_certified_words(&TestProvider(response), &p, words.to_vec())
        };
        let result = release(accept.as_bytes(), &w).unwrap();
        assert_eq!(result.radii.len(), 2);
        assert_eq!(result.observed, w);
        for bad in [
            "",
            "AXIOMAD-CERT-1 4 1 2 3 4 2 0 1 1 2",
            "AXIOMAD-CERT-2 4 1 2 3 4 2 0 1 1 2\n",
            "AXIOMAD-CERT-1 3 1 2 3 2 0 1 1 2\n",
            "AXIOMAD-CERT-1 4 1 9 3 4 2 0 1 1 2\n",
            "AXIOMAD-CERT-1 4 1 2 3 4 1 0 1\n",
            "AXIOMAD-CERT-1 4 1 2 3 4 2 0 0 1 2\n",
            "AXIOMAD-CERT-1 4 1 2 3 4 2 -1 1 1 2\n",
            "AXIOMAD-CERT-1 4 1 2 3 4 2 0 1 01 2\n",
            "AXIOMAD-CERT-1 4 1 2 3 4 2 0 1 1 2 0\n",
            "AXIOMAD-CERT-1 4 1 2 3 4 2 0 1 1 2\n\n",
        ] {
            assert!(release(bad.as_bytes(), &w).is_none(), "{bad:?}");
        }
        assert!(release(accept.as_bytes(), &[4, 3]).is_none());
        assert!(release(&vec![b'0'; MAX_RECEIPT_BYTES + 1], &w).is_none());
    }

    #[test]
    fn decimal_decoder_matches_legacy_and_handles_boundaries() {
        let check = |s: &str| {
            let old = !s.is_empty()
                && (s == "0" || !s.starts_with('0'))
                && s.bytes().all(|b| b.is_ascii_digit());
            assert_eq!(canonical_nat(s), old, "{s:?}");
            assert_eq!(
                decode_decimal_u64(s.as_bytes()),
                if old { s.parse::<u64>().ok() } else { None },
                "{s:?}"
            );
        };
        for s in [
            "",
            "0",
            "00",
            "01",
            "1",
            "18446744073709551614",
            "18446744073709551615",
            "18446744073709551616",
            "99999999999999999999",
            "-1",
            "+1",
            "1e3",
            " 1",
            "1 ",
            "1\n",
            "1\r",
            "1\0",
            "１２",
            "١٢",
        ] {
            check(s);
        }
        for a in 0..=127u8 {
            for b in 0..=127u8 {
                let bytes = [a, b];
                check(std::str::from_utf8(&bytes).unwrap());
            }
        }
        let mut state = 0x41c64e6du64;
        for _ in 0..10_000 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            let decimal = state.to_string();
            check(&decimal);
            check(&format!("{decimal}0"));
            check(&format!("0{decimal}"));
        }
        // Radius fields must remain unbounded (only echoed words and counts
        // are restricted to u64). Preserve a CRLF receipt and a long radius.
        let radius = format!("1{}", "0".repeat(4000));
        let line = format!("AXIOMAD-CERT-1 1 {} 1 1 {radius}\r\n", u64::MAX);
        let r = parse_receipt(&[u64::MAX], line.as_bytes()).unwrap();
        assert_eq!(r.echo, [u64::MAX]);
        assert_eq!(r.radii[0].denominator(), radius);
        assert!(parse_receipt(
            &[u64::MAX],
            b"AXIOMAD-CERT-1 1 18446744073709551616 1 0 1\n"
        )
        .is_err());
        assert!(parse_receipt(&[1], b"AXIOMAD-CERT-1 1 1 1 0 \xff\n").is_err());
    }

    #[test]
    fn bounded_group_serializer_matches_reference_layout() {
        let values = [0, u64::MAX, (-0.0f64).to_bits(), 1];
        for prefix_len in [0, 1, 200, 247, 252, 253, 254, 255, 256, 257] {
            for n in 0..=25 {
                for d in 0..=25 {
                    for tag in [0, 1, 2, u64::MAX] {
                        for active in [false, true] {
                            let words: Vec<_> = (0..n).map(|i| values[i % values.len()]).collect();
                            let directions: Vec<_> =
                                (0..d).map(|i| values[(i + 1) % values.len()]).collect();
                            let prefix = vec![42; prefix_len];
                            let mut actual = prefix.clone();
                            let valid = (1..=24).contains(&n)
                                && (tag == 1 || (tag == 0 && n == 1))
                                && d == if active { n } else { 0 }
                                && prefix_len + 3 + n + d <= 256;
                            let accepted =
                                append_group(&mut actual, tag, active, &words, &directions);
                            assert_eq!(accepted, valid);
                            let mut expected = prefix;
                            if valid {
                                expected.extend([tag, n as u64, u64::from(active)]);
                                expected.extend(&words);
                                expected.extend(&directions);
                            }
                            assert_eq!(actual, expected);
                        }
                    }
                }
            }
        }
        for prefix_len in [0, 255, 256, 257] {
            for n in [0, 1, 2, 255, 256, 257] {
                let mut out = vec![42; prefix_len];
                let mut expected = out.clone();
                let words = vec![u64::MAX; n];
                let fits = prefix_len + n <= 256;
                if fits {
                    expected.extend(&words);
                }
                assert_eq!(append_words(&mut out, &words), fits);
                assert_eq!(out, expected);
            }
        }
    }

    #[test]
    fn packet_binds_shapes_literals_activity_and_word_order() {
        let inputs = [
            Input {
                shape: Shape::Vector(1),
                active: true,
            },
            Input {
                shape: Shape::Scalar,
                active: false,
            },
        ];
        let literal = [-0.];
        let ops = [
            Op::Constant(Shape::Vector(1), &literal),
            Op::Add(0, 2),
            Op::Sum(3),
        ];
        let plan = CertifiedPlan::prepare(&inputs, &ops, 4, true).unwrap();
        let observed = [4, 5, 6];
        let p = plan
            .packet(
                &[2., 3.],
                &[-1.],
                AbsoluteTolerance::new(1, 100).unwrap(),
                &observed,
            )
            .unwrap();
        assert_eq!(
            p,
            [
                1,
                2,
                1,
                3,
                4,
                1,
                1,
                100,
                1,
                1,
                1,
                2f64.to_bits(),
                (-1f64).to_bits(),
                0,
                1,
                0,
                3f64.to_bits(),
                1,
                1,
                0,
                (-0f64).to_bits(),
                0,
                0,
                0,
                1,
                0,
                2,
                5,
                3,
                0,
                3,
                4,
                5,
                6
            ]
        );
    }
}
