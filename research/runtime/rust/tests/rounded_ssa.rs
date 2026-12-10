use axiomad_v2::exact_matvec::ActiveWord;
use axiomad_v2::exact_ssa_extended::{exact_ssa_extended_ad, Instruction::*};
use axiomad_v2::rounded_ssa::{rounded_ssa_ad, rounded_ssa_forward, BoundedWord};

fn w(v: f64, d: f64) -> ActiveWord {
    ActiveWord {
        value: v.to_bits(),
        direction: d.to_bits(),
    }
}
fn contains(r: BoundedWord, expected: f64) {
    assert!(
        f64::from_bits(r.lower()) <= expected,
        "lower={:?} expected={expected}",
        r
    );
    assert!(
        expected <= f64::from_bits(r.upper()),
        "upper={:?} expected={expected}",
        r
    );
    assert!(f64::from_bits(r.lower()) <= f64::from_bits(r.estimate()));
    assert!(f64::from_bits(r.estimate()) <= f64::from_bits(r.upper()));
}
#[test]
fn nonexact_reciprocal_and_sqrt() {
    let x = [w(3., 1.), w(2., -1.)];
    let c = [Reciprocal(0), Sqrt(1), Add(2, 3)];
    assert!(exact_ssa_extended_ad(&x, &c).is_none());
    let (t, a) = rounded_ssa_ad(&x, &c).unwrap();
    assert_eq!(rounded_ssa_forward(&x, &c).unwrap(), t);
    let root = 2f64.sqrt();
    contains(t[4].0, 1. / 3. + root);
    contains(t[4].1, -1. / 9. - 0.5 / root);
    contains(a[0].0, -1. / 9.);
    contains(a[0].1, 2. / 27.);
    contains(a[1].0, 0.5 / root);
    contains(a[1].1, 0.25 / (2. * root));
}
#[test]
fn repeated_and_unused_edges() {
    let (t, a) = rounded_ssa_ad(&[w(2.5, 0.25), w(-2., -3.)], &[Fma(0, 0, 0)]).unwrap();
    contains(t[2].0, 8.75);
    contains(t[2].1, 1.5);
    contains(a[0].0, 6.);
    contains(a[0].1, 0.5);
    contains(a[1].0, 0.);
    contains(a[1].1, 0.);
    let (t, a) = rounded_ssa_ad(&[w(-3.1, 2.)], &[Div(0, 0)]).unwrap();
    contains(t[1].0, 1.);
    contains(t[1].1, 0.);
    contains(a[0].0, 0.);
    contains(a[0].1, 0.);
}
#[test]
fn domain_rejection_and_subnormals() {
    assert!(rounded_ssa_ad(&[], &[]).is_none());
    assert!(rounded_ssa_ad(&[w(1., 0.)], &[Add(0, 1)]).is_none());
    for z in [0., -0.] {
        assert!(rounded_ssa_ad(&[w(z, 1.)], &[Reciprocal(0)]).is_none());
        assert!(rounded_ssa_ad(&[w(z, 1.)], &[Sqrt(0)]).is_none());
        assert!(rounded_ssa_ad(&[w(z, 1.)], &[Div(0, 0)]).is_none());
    }
    assert!(rounded_ssa_ad(&[w(-2., 1.)], &[Sqrt(0)]).is_none());
    assert!(rounded_ssa_ad(&[w(f64::INFINITY, 0.)], &[]).is_none());
    assert!(rounded_ssa_ad(&[w(1., f64::NAN)], &[]).is_none());
    assert!(rounded_ssa_ad(&[w(f64::MAX, 0.)], &[Add(0, 0)]).is_none());
    // An interval enclosing a cancellation cannot safely be used as a divisor.
    assert!(rounded_ssa_ad(&[w(1., 1.)], &[Sub(0, 0), Reciprocal(1)]).is_none());
    let z = f64::from_bits(1);
    let (t, _) = rounded_ssa_ad(&[w(z, 0.)], &[Add(0, 0)]).unwrap();
    contains(t[1].0, 2. * z);
    let (t, _) = rounded_ssa_ad(&[w(-0., 0.)], &[Neg(0)]).unwrap();
    assert_eq!(t[1].0.estimate(), 0);
}
#[test]
fn exact_values_are_inside_rounded_enclosure() {
    let x = [w(4., 2.), w(2., 1.)];
    let c = [
        Sqrt(0),
        Reciprocal(1),
        Mul(2, 3),
        Square(4),
        Fma(5, 1, 1),
        Div(6, 1),
        Neg(7),
        Sub(8, 7),
        Add(9, 0),
    ];
    let (exact, exadj) = exact_ssa_extended_ad(&x, &c).unwrap();
    let (trace, adj) = rounded_ssa_ad(&x, &c).unwrap();
    for (a, b) in trace.iter().zip(exact).chain(adj.iter().zip(exadj)) {
        contains(a.0, f64::from_bits(b.0));
        contains(a.1, f64::from_bits(b.1));
    }
}

#[test]
fn division_and_reciprocal_domain_and_signs() {
    // Negative denominator; the numerator interval crosses zero after
    // cancellation, which is safe (only the denominator excludes zero).
    let x = [w(7., 1.), w(-3., 0.)];
    let code = [Div(0, 1), Reciprocal(1), Sub(0, 0), Div(4, 1)];
    let trace = rounded_ssa_forward(&x, &code).unwrap();
    contains(trace[2].0, -7. / 3.);
    contains(trace[2].1, -1. / 3.);
    contains(trace[3].0, -1. / 3.);
    contains(trace[5].0, 0.);
    // Nonzero but subnormal: exact quotient is halfway to the first positive
    // subnormal. The native padded interval must include that midpoint.
    let z = f64::from_bits(1);
    let trace = rounded_ssa_forward(&[w(z, 0.), w(2., 0.)], &[Div(0, 1)]).unwrap();
    assert!(f64::from_bits(trace[2].0.lower()) <= 0.);
    assert!(f64::from_bits(trace[2].0.upper()) >= z);
    // Neither signed zero nor an interval straddling zero may be a divisor.
    for zero in [0., -0.] {
        let x = [w(1., 0.), w(zero, 0.)];
        assert!(rounded_ssa_forward(&x, &[Div(0, 1)]).is_none());
        assert!(rounded_ssa_forward(&x, &[Reciprocal(1)]).is_none());
    }
    let x = [w(1., 0.)];
    assert!(rounded_ssa_forward(&x, &[Sub(0, 0), Div(0, 1)]).is_none());
    assert!(rounded_ssa_forward(&x, &[Sub(0, 0), Reciprocal(1)]).is_none());
}

#[test]
fn fused_and_sqrt_boundaries() {
    // The exact fused result survives cancellation even when the separately
    // rounded product would be one. Check the actual rounded SSA value word.
    let e = 2.0_f64.powi(-27);
    let inputs = [w(1. + e, 0.), w(1. - e, 0.), w(-1., 0.)];
    let trace = rounded_ssa_forward(&inputs, &[Fma(0, 1, 2)]).unwrap();
    let expected = -e * e;
    assert_eq!(trace[3].0.estimate(), expected.to_bits());
    contains(trace[3].0, expected);

    // Cancellation makes the first interval straddle zero. The fused hull
    // must accommodate both signs, as must the other two non-point operands.
    let inputs = [w(1., 0.), w(-3., 0.), w(0.125, 0.)];
    let trace = rounded_ssa_forward(
        &inputs,
        &[Sub(0, 0), Add(1, 1), Add(2, 2), Fma(3, 4, 5)],
    )
    .unwrap();
    contains(trace[6].0, 0.25);
    for a in [trace[3].0.lower(), trace[3].0.upper()] {
        for b in [trace[4].0.lower(), trace[4].0.upper()] {
            for c in [trace[5].0.lower(), trace[5].0.upper()] {
                contains(
                    trace[6].0,
                    f64::from_bits(a).mul_add(f64::from_bits(b), f64::from_bits(c)),
                );
            }
        }
    }

    // Strict positivity is required even if the estimate is positive.
    let inputs = [w(f64::from_bits(1), 0.), w(1., 0.)];
    assert!(rounded_ssa_forward(&inputs, &[Mul(0, 1), Sqrt(2)]).is_none());
    for x in [-1., -0., 0.] {
        assert!(rounded_ssa_forward(&[w(x, 0.)], &[Sqrt(0)]).is_none());
    }
    let x = 2.0_f64.powi(-100);
    let trace = rounded_ssa_forward(&[w(x, 0.)], &[Sqrt(0)]).unwrap();
    contains(trace[1].0, x.sqrt());
}

#[test]
fn every_local_opcode_value_jvp_gradient_and_directional_gradient() {
    // All reference components are exactly representable. A single-node AD
    // graph with seed (1,0) exposes the local edge coefficient pairs at the
    // inputs; unused input positions must continue to enclose zero.
    let x = [w(4., 2.), w(-2., 3.), w(3., -1.)];
    let cases = [
        (Add(0, 1), (2., 5.), [(1., 0.), (1., 0.), (0., 0.)]),
        (Sub(0, 1), (6., -1.), [(1., 0.), (-1., 0.), (0., 0.)]),
        (Mul(0, 1), (-8., 8.), [(-2., 3.), (4., 2.), (0., 0.)]),
        (Neg(0), (-4., -2.), [(-1., 0.), (0., 0.), (0., 0.)]),
        (Square(0), (16., 16.), [(8., 4.), (0., 0.), (0., 0.)]),
        (
            Reciprocal(0),
            (0.25, -0.125),
            [(-0.0625, 0.0625), (0., 0.), (0., 0.)],
        ),
        (Div(0, 1), (-2., -4.), [(-0.5, -0.75), (-1., -3.5), (0., 0.)]),
        (Fma(0, 1, 2), (-5., 7.), [(-2., 3.), (4., 2.), (1., 0.)]),
        (Sqrt(0), (2., 0.5), [(0.25, -0.0625), (0., 0.), (0., 0.)]),
    ];
    for (op, expected, coeffs) in cases {
        let (trace, adj) = rounded_ssa_ad(&x, &[op]).unwrap();
        assert_eq!(trace.len(), 4);
        contains(trace[3].0, expected.0);
        contains(trace[3].1, expected.1);
        for (pair, expected) in adj.iter().zip(coeffs) {
            contains(pair.0, expected.0);
            contains(pair.1, expected.1);
        }
        contains(adj[3].0, 1.);
        contains(adj[3].1, 0.);
    }
}

#[test]
fn shared_graph_and_repeated_edges_enclose_all_reverse_positions() {
    // Let p=x*(y+1), b=p^2+p*y, f=b*(x+1). The third input is unused.
    // Differentiate these real expressions independently of the sweep order.
    let x = [w(2., 0.5), w(3., -1.), w(5., 4.)];
    let code = [Fma(0, 1, 0), Square(3), Mul(3, 1), Add(4, 5), Fma(6, 0, 6)];
    let (trace, adj) = rounded_ssa_ad(&x, &code).unwrap();
    assert_eq!(rounded_ssa_forward(&x, &code).unwrap(), trace);
    let expected_trace = [
        (2., 0.5),
        (3., -1.),
        (5., 4.),
        (8., 0.),
        (64., 0.),
        (24., -8.),
        (88., -8.),
        (264., 20.),
    ];
    let expected_adj = [
        (316., -39.),
        (138., 45.5),
        (0., 0.),
        (57., 6.5),
        (3., 0.5),
        (3., 0.5),
        (3., 0.5),
        (1., 0.),
    ];
    assert_eq!(trace.len(), expected_trace.len());
    assert_eq!(adj.len(), expected_adj.len());
    for (p, expected) in trace.iter().zip(expected_trace) {
        contains(p.0, expected.0);
        contains(p.1, expected.1);
    }
    for (p, expected) in adj.iter().zip(expected_adj) {
        contains(p.0, expected.0);
        contains(p.1, expected.1);
    }
}

#[test]
fn graph_final_input_seed_and_chronological_rejection() {
    let x = [w(-2., 7.), w(4., -3.)];
    let (trace, adj) = rounded_ssa_ad(&x, &[]).unwrap();
    assert_eq!(trace.len(), 2);
    contains(trace[1].0, 4.);
    contains(trace[1].1, -3.);
    contains(adj[0].0, 0.);
    contains(adj[0].1, 0.);
    contains(adj[1].0, 1.);
    contains(adj[1].1, 0.);
    assert!(rounded_ssa_ad(&[], &[]).is_none());
    // An instruction may not refer to itself or any future position.
    assert!(rounded_ssa_ad(&x, &[Add(0, 2)]).is_none());
    assert!(rounded_ssa_ad(&x, &[Neg(0), Fma(0, 2, 4)]).is_none());
}
