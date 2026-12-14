//! Independent structural and exact-word regressions for the staged builders.
//! Compiled only as a child of the temporary seeded module.
use super::*;

fn word(value: u64, direction: u64) -> ActiveWord {
    ActiveWord { value, direction }
}

// Verify the decoded integer using u128 rather than the host f64 conversion.
#[test]
fn count_decode_exact() {
    for n in 1..=MAX_NODES {
        let bits = count_word(n).unwrap();
        let biased = (bits >> 52) & 2047;
        assert_eq!(bits >> 63, 0);
        assert!((1023..=1043).contains(&biased));
        let significand = (1u128 << 52) | ((bits & ((1u64 << 52) - 1)) as u128);
        assert_eq!(significand << (biased - 1023), (n as u128) << 52);
    }
    for n in [0, MAX_NODES + 1, usize::MAX] {
        assert_eq!(count_word(n), None);
    }
}

// Closed-form position formulas, independent of the builder's mutable acc,
// code.len() and ss updates. Compare every opcode, operand and output.
fn expected_reduction(n: usize, kind: Reduction) -> (Vec<Instruction>, Vec<usize>) {
    let inputs = n + match kind {
        Reduction::Mean => 1,
        Reduction::SampleSd => 2,
        _ => 0,
    };
    let prefix = |i| if i == 0 { 0 } else { inputs + i - 1 };
    let mut ops: Vec<_> = (1..n).map(|i| {
        if kind == Reduction::Product { Instruction::Mul(prefix(i - 1), i) }
        else { Instruction::Add(prefix(i - 1), i) }
    }).collect();
    let out = match kind {
        Reduction::CumulativeSum => (0..n).map(prefix).collect(),
        Reduction::Sum | Reduction::Product => vec![prefix(n - 1)],
        Reduction::Mean => {
            ops.push(Instruction::Div(prefix(n - 1), n));
            vec![2 * n]
        }
        Reduction::SampleSd => {
            let base = 2 * n + 2;
            ops.push(Instruction::Div(prefix(n - 1), n));
            for i in 0..n {
                let c = base + if i == 0 { 0 } else { 3 * i - 1 };
                ops.extend([Instruction::Sub(i, base - 1), Instruction::Square(c)]);
                if i > 0 { ops.push(Instruction::Add(base + 3 * (i - 1) + 1, c + 1)); }
            }
            ops.extend([Instruction::Div(base + 3 * (n - 1) + 1, n + 1),
                        Instruction::Sqrt(base + 3 * n - 1)]);
            vec![base + 3 * n]
        }
    };
    (ops, out)
}

#[test]
fn reduction_exact_program() {
    for n in 1..=128 {
        for kind in [Reduction::Sum, Reduction::Product, Reduction::CumulativeSum,
                     Reduction::Mean, Reduction::SampleSd] {
            if n == 1 && kind == Reduction::SampleSd { continue; }
            let p = reduction_plan(n, kind).unwrap();
            let (code, outputs) = expected_reduction(n, kind);
            assert_eq!(p.instructions(), code.as_slice(), "n={n}");
            assert_eq!(p.outputs(), outputs.as_slice(), "n={n}");
            assert_eq!(p.data_inputs, n);
            let expected_constants = match kind {
                Reduction::Mean => vec![n],
                Reduction::SampleSd => vec![n, n - 1],
                _ => vec![],
            };
            assert_eq!(p.constants().len(), expected_constants.len());
            for (constant, value) in p.constants().iter().zip(expected_constants) {
                assert_eq!(constant.value, (value as f64).to_bits());
                assert_eq!(constant.direction, 0);
            }
        }
    }
}

#[test]
fn reduction_exact_extent_boundary() {
    for (kind, max_n) in [
        (Reduction::Sum, (MAX_NODES + 1) / 2),
        (Reduction::Product, (MAX_NODES + 1) / 2),
        (Reduction::CumulativeSum, (MAX_NODES + 1) / 2),
        (Reduction::Mean, (MAX_NODES - 1) / 2),
        (Reduction::SampleSd, (MAX_NODES - 3) / 5),
    ] {
        let p = reduction_plan(max_n, kind).unwrap();
        let (code, outputs) = expected_reduction(max_n, kind);
        assert_eq!(p.instructions(), code.as_slice());
        assert_eq!(p.outputs(), outputs.as_slice());
        assert!(p.tape_len() <= MAX_NODES);
        assert!(reduction_plan(max_n + 1, kind).is_none());
        assert!(reduction_plan(0, kind).is_none());
        assert!(reduction_plan(usize::MAX, kind).is_none());
    }
    assert!(reduction_plan(1, Reduction::SampleSd).is_none());
}

#[test]
fn input_mask_signed_zero_and_dense_seeds() {
    let neg_zero = 1u64 << 63;
    let inputs = [word(neg_zero, neg_zero), word(neg_zero, neg_zero), word(ONE, neg_zero)];
    let seeds = [word(neg_zero, neg_zero), word(ONE, ONE), word(neg_zero, ONE)];
    let (trace, adj) = seeded_ad(&inputs, &[true, false, true], &[], &seeds).unwrap();
    assert_eq!(trace[0], (constant(neg_zero), constant(neg_zero)));
    assert_eq!(trace[1], (constant(neg_zero), constant(0)));
    assert_eq!(trace[2], (constant(ONE), constant(neg_zero)));
    assert_eq!(adj[0], (constant(neg_zero), constant(neg_zero)));
    assert_eq!(adj[1], (constant(0), constant(0)));
    assert_eq!(adj[2], (constant(neg_zero), constant(ONE)));
}

#[test]
fn input_and_seed_nonfinite_rejection() {
    let finite = word(ONE, 0);
    for bad in [0x7ff0_0000_0000_0000, 0xfff0_0000_0000_0000,
                0x7ff0_0000_0000_0001, 0xfff8_0000_0000_0000] {
        for active in [true, false] {
            for invalid in [word(bad, 0), word(ONE, bad)] {
                assert!(seeded_ad(&[invalid], &[active], &[], &[finite]).is_none());
                assert!(seeded_ad(&[finite], &[active], &[], &[invalid]).is_none());
            }
        }
    }
    assert!(seeded_ad(&[finite], &[true], &[], &[finite, finite]).is_none());
    assert!(seeded_ad(&[finite], &[true, false], &[], &[finite]).is_none());
}
