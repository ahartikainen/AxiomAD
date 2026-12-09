use axiomad_v2::exact_negation::{exact_negation_chain_words, exact_negation_words, NegationJet};

const SIGN: u64 = 1 << 63;
const ONE: u64 = 0x3ff0_0000_0000_0000;

fn expected(x: u64, d: u64, n: u64) -> Option<NegationJet> {
    if !f64::from_bits(x).is_finite() || !f64::from_bits(d).is_finite() {
        return None;
    }
    let mask = if n & 1 == 1 { SIGN } else { 0 };
    Some(NegationJet {
        value: x ^ mask,
        tangent: d ^ mask,
        gradient: ONE ^ mask,
        hvp: 0,
    })
}

#[test]
fn all_exponent_classes_and_payload_boundaries() {
    let fractions = [0, 1, (1 << 51) - 1, 1 << 51, (1 << 52) - 1];
    let counts = [0, 1, 2, 3, u64::MAX - 1, u64::MAX];
    for sign in [0, SIGN] {
        for exp in 0..2048 {
            for frac in fractions {
                let x = sign | (exp << 52) | frac;
                for n in counts {
                    assert_eq!(exact_negation_chain_words(x, ONE, n), expected(x, ONE, n));
                    assert_eq!(exact_negation_chain_words(ONE, x, n), expected(ONE, x, n));
                }
                assert_eq!(exact_negation_words(x, ONE), expected(x, ONE, 1));
            }
        }
    }
}

#[test]
fn independent_words_and_chain_parities() {
    let mut state = 0x971f_653d_812b_9931_u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..100_000 {
        let (x, d, n) = (next(), next(), next());
        assert_eq!(exact_negation_chain_words(x, d, n), expected(x, d, n));
        assert_eq!(exact_negation_words(x, d), expected(x, d, 1));
    }
}

#[test]
fn exact_chain_matches_existing_scalar_graph_on_finite_fixtures() {
    use axiomad_v2::v4_bulk::{Input, Op, Plan, Shape};
    use axiomad_v2::v4_special::SpecialFunction;
    for n in 1..=16 {
        let ops: Vec<_> = (0..n)
            .map(|input| Op::Special {
                input,
                function: SpecialFunction::Neg,
            })
            .collect();
        let inputs = [Input {
            shape: Shape::Scalar,
            active: true,
        }];
        for reuse in [false, true] {
            let plan = Plan::prepare(&inputs, &ops, n, reuse).unwrap();
            let mut workspace = plan.mixed_workspace();
            for x in [-3.0_f64, -0.0, 0.0, f64::from_bits(1), f64::MAX] {
                for d in [-2.0_f64, -0.0, 0.0, f64::MIN_POSITIVE] {
                    let jet =
                        exact_negation_chain_words(x.to_bits(), d.to_bits(), n as u64).unwrap();
                    let (v, g, h) = workspace.hvp(&[x], &[d]).unwrap();
                    assert_eq!(v.to_bits(), jet.value);
                    assert_eq!(g[0], f64::from_bits(jet.gradient));
                    assert_eq!(h[0], f64::from_bits(jet.hvp));
                }
            }
        }
    }
}
