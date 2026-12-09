//! Independent forward oracle for the scalar negation/literal fragment.
use axiomad_v2::v4_bulk::{Input, Op, Plan, Shape};
use axiomad_v2::v4_negation_graph::{evaluate_graph, NegationOp};
use axiomad_v2::v4_special::SpecialFunction;

fn next(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s
}
fn finite(s: &mut u64) -> u64 {
    let x = next(s);
    if f64::from_bits(x).is_finite() {
        x
    } else {
        x ^ (1 << 62)
    }
}

#[test]
fn graph_forward_oracle() {
    let mut seed = 0x4abc_18f0_1342_9951;
    for case in 0..2048 {
        let n = 1 + (next(&mut seed) % 8) as usize;
        let m = 1 + (next(&mut seed) % 40) as usize;
        let active: Vec<_> = (0..n).map(|_| next(&mut seed) & 1 != 0).collect();
        let x: Vec<_> = (0..n).map(|_| finite(&mut seed)).collect();
        let k = active.iter().filter(|&&b| b).count();
        let d: Vec<_> = (0..k).map(|_| finite(&mut seed)).collect();
        let mut values: Vec<_> = x.iter().map(|&w| f64::from_bits(w)).collect();
        let mut tangents = Vec::new();
        let mut gradients = Vec::new();
        let mut j = 0;
        for &a in &active {
            let mut g = vec![0_i8; k];
            if a {
                g[j] = 1;
                tangents.push(f64::from_bits(d[j]));
                j += 1;
            } else {
                tangents.push(0.0);
            }
            gradients.push(g);
        }
        let mut ops = Vec::new();
        let mut constants = Vec::new();
        for i in 0..m {
            if next(&mut seed) % 4 == 0 {
                let w = finite(&mut seed);
                constants.push([f64::from_bits(w)]);
                ops.push(NegationOp::Literal(w));
                values.push(f64::from_bits(w));
                tangents.push(0.0);
                gradients.push(vec![0; k]);
            } else {
                let p = (next(&mut seed) % (n + i) as u64) as usize;
                ops.push(NegationOp::Neg(p));
                values.push(-values[p]);
                tangents.push(-tangents[p]);
                gradients.push(gradients[p].iter().map(|v| -*v).collect());
            }
        }
        let output = (next(&mut seed) % (n + m) as u64) as usize;
        let r = evaluate_graph(&active, &ops, output, &x, Some(&d)).unwrap();
        assert_eq!(r.value, values[output].to_bits(), "case {case}");
        assert_eq!(r.tangent, tangents[output].to_bits(), "case {case}");
        assert_eq!(r.active_count, k);
        for (i, &g) in gradients[output].iter().enumerate() {
            assert_eq!(r.gradient_word(i), Some(f64::from(g).to_bits()));
            assert_eq!(r.hvp_word(i), Some(0));
        }
        assert_eq!(r.gradient_word(k), None);
        assert_eq!(r.hvp_word(k), None);
        if case < 128 {
            let typed_inputs: Vec<_> = active
                .iter()
                .map(|&active| Input {
                    shape: Shape::Scalar,
                    active,
                })
                .collect();
            let mut literals = constants.iter();
            let typed: Vec<_> = ops
                .iter()
                .map(|op| match op {
                    NegationOp::Literal(_) => Op::Constant(Shape::Scalar, literals.next().unwrap()),
                    NegationOp::Neg(input) => Op::Special {
                        input: *input,
                        function: SpecialFunction::Neg,
                    },
                })
                .collect();
            let xx: Vec<_> = x.iter().map(|&w| f64::from_bits(w)).collect();
            let dd: Vec<_> = d.iter().map(|&w| f64::from_bits(w)).collect();
            for reuse in [false, true] {
                // The typed planner has additional admission restrictions.
                let plan = Plan::prepare(&typed_inputs, &typed, output, reuse).unwrap();
                let mut ws = plan.integer_checked_workspace().unwrap();
                let (v, g, h) = ws.hvp(&xx, &dd).unwrap();
                assert_eq!(v.to_bits(), r.value);
                assert_eq!(g.len(), k);
                for i in 0..k {
                    assert_eq!(g[i].to_bits(), r.gradient_word(i).unwrap());
                    assert_eq!(h[i].to_bits(), 0);
                }
                assert!(ws.gradient(&xx[..n - 1]).is_err());
                let (v, g) = ws.gradient(&xx).unwrap();
                assert_eq!(v.to_bits(), r.value);
                assert_eq!(g.len(), k);
            }
        }
    }
}

#[test]
fn graph_admission_and_word_boundaries() {
    let z = 0_u64;
    let s = 1_u64 << 63;
    let nan = f64::NAN.to_bits();
    let inf = f64::INFINITY.to_bits();
    let a = [true, false, true];
    let ops = [NegationOp::Neg(0), NegationOp::Neg(1), NegationOp::Neg(3)];
    for w in [z, s, 1, s | 1, 0x7fef_ffff_ffff_ffff, 0xffef_ffff_ffff_ffff] {
        let r = evaluate_graph(&a, &ops, 3, &[w, z, s], Some(&[w, s])).unwrap();
        assert_eq!(r.value, w ^ s);
        assert_eq!(r.tangent, w ^ s);
        assert_eq!(r.gradient_word(0), Some((-1.0_f64).to_bits()));
        assert_eq!(r.gradient_word(1), Some(0));
        let r = evaluate_graph(&a, &ops, 4, &[w, w, s], Some(&[w, s])).unwrap();
        assert_eq!(r.value, w ^ s);
        assert_eq!(r.tangent, s);
        assert_eq!(r.gradient_word(0), Some(0));
    }
    assert!(evaluate_graph(&a, &ops, 3, &[z, nan, z], Some(&[z, z])).is_none());
    assert!(evaluate_graph(&a, &ops, 3, &[z, z, z], Some(&[z, inf])).is_none());
    assert!(evaluate_graph(&a, &ops, 3, &[z, z, z], Some(&[z])).is_none());
    assert!(evaluate_graph(&a, &ops, 3, &[z, z], None).is_none());
    assert!(evaluate_graph(&a, &[NegationOp::Neg(3)], 0, &[z, z, z], None).is_none());
    assert!(evaluate_graph(&a, &[NegationOp::Literal(nan)], 0, &[z, z, z], None).is_none());
    assert!(evaluate_graph(&a, &ops, 6, &[z, z, z], None).is_none());
    let r = evaluate_graph(
        &[],
        &[NegationOp::Literal(s), NegationOp::Neg(0)],
        1,
        &[],
        Some(&[]),
    )
    .unwrap();
    assert_eq!(r.value, 0);
    assert_eq!(r.active_count, 0);
}
