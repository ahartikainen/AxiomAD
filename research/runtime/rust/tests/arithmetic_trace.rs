use axiomad_v2::{verify_arithmetic_trace, ArithmeticTraceRow};

fn row(op: u8, a: usize, b: usize, c: usize) -> ArithmeticTraceRow {
    ArithmeticTraceRow { op, a, b, c }
}

#[test]
fn trace_all_scalar_operations_and_bad_dependencies() {
    // Inputs: 2, 4, -1. Every subsequent word is a result, and later rows
    // intentionally reuse earlier results rather than independent operands.
    let rows = [
        row(0, 0, 0, 0), // -2
        row(1, 3, 0, 0), // 4
        row(2, 4, 0, 0), // 1/4
        row(3, 5, 5, 0), // 1/2
        row(4, 6, 2, 0), // 3/2
        row(5, 7, 0, 0), // 3
        row(6, 8, 0, 0), // 3/2
        row(7, 4, 0, 0), // 2
        row(8, 9, 10, 2), // 2
    ];
    let words = [2.0_f64, 4., -1., -2., 4., 0.25, 0.5, 1.5, 3., 1.5, 2., 2.].map(f64::to_bits);
    assert!(verify_arithmetic_trace(&words, &rows));
    for i in 3..words.len() {
        let mut bad = words;
        bad[i] ^= 1;
        assert!(!verify_arithmetic_trace(&bad, &rows), "result {i}");
    }
    for i in 0..rows.len() {
        let mut bad = rows;
        bad[i].a = i + 3;
        assert!(!verify_arithmetic_trace(&words, &bad));
        bad = rows;
        bad[i].op = 255;
        assert!(!verify_arithmetic_trace(&words, &bad));
    }
    assert!(!verify_arithmetic_trace(&words[..rows.len()], &rows));
    assert!(!verify_arithmetic_trace(&[], &[]));
    assert!(verify_arithmetic_trace(&[0], &[]));
    assert!(!verify_arithmetic_trace(&[f64::NAN.to_bits(), 0], &[]));
    assert!(!verify_arithmetic_trace(&[0; 1_000_001], &[]));
}

#[test]
fn trace_fails_closed_at_domain_and_alignment_boundaries() {
    assert!(verify_arithmetic_trace(
        &[1.0_f64.to_bits(), 3.0_f64.to_bits(), (1.0_f64 / 3.0).to_bits()],
        &[row(6, 0, 1, 0)],
    ));
    assert!(!verify_arithmetic_trace(&[0, 0], &[row(2, 0, 0, 0)]));
    assert!(!verify_arithmetic_trace(&[(-1.0_f64).to_bits(), 0], &[row(7, 0, 0, 0)]));
    assert!(!verify_arithmetic_trace(
        &[1.0_f64.to_bits(), 1, 1.0_f64.to_bits()],
        &[row(3, 0, 1, 0)],
    ));
}
