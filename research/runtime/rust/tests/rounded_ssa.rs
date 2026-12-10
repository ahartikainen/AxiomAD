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
