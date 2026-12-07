use axiomad_v2::{
    structured::{Policy, Prepared},
    Prepared as Scalar,
};

fn matrix(m: usize, n: usize, a: impl Fn(usize, usize) -> i64) -> String {
    let c = (0..m)
        .flat_map(|i| {
            (0..n).map({
                let a = &a;
                move |j| format!("l:{}:1", a(i, j))
            })
        })
        .collect::<Vec<_>>()
        .join(" ");
    format!("AXIOMAD 2\ninputs 0 0 {n}\nmat 0 {m} {n} {c}\noutput 0")
}
#[test]
fn automatic_structures() {
    let cases = [
        (
            matrix(24, 24, |i, j| if i == j { 3 } else { 0 }),
            "diagonal",
        ),
        (
            matrix(23, 29, |i, j| {
                if j == (i * 7) % 29 || j == (i * 7 + 3) % 29 {
                    3
                } else {
                    0
                }
            }),
            "sparse",
        ),
        (
            matrix(24, 27, |i, j| {
                ((i % 5 + 1) * (j % 7 + 1) + (i % 3) * (j % 4)) as i64
            }),
            "lowrank",
        ),
        (
            matrix(24, 24, |i, j| {
                let a = if i / 6 == j / 6 { 3 } else { 1 };
                let b = if i % 6 == j % 6 { 5 } else { 2 };
                a * b
            }),
            "kron",
        ),
    ];
    for (text, kind) in cases {
        let fast = Prepared::prepare(&text, &[], Policy::Reassociate).unwrap();
        let ordered = Prepared::prepare(&text, &[], Policy::Ordered).unwrap();
        let s = fast.stats();
        assert_eq!(ordered.stats().dense, 1);
        assert_eq!(
            match kind {
                "diagonal" => s.diagonal,
                "sparse" => s.sparse,
                "lowrank" => s.low_rank,
                "kron" => s.kronecker,
                _ => 0,
            },
            1,
            "{kind}: {s:?}"
        );
        let n = fast.input_shapes()[0];
        let m = fast.output_size();
        let x = (0..n).map(|i| (i % 5) as f64 - 2.0).collect::<Vec<_>>();
        let dx = vec![1.0; n];
        let w = vec![2.0; m];
        let dw = vec![-1.0; m];
        let expected = Scalar::prepare(&text, &[])
            .unwrap()
            .run(&[], &x, &[], &w, &dx, &dw)
            .unwrap();
        assert_eq!(fast.run(&[], &x, &[], &w, &dx, &dw).unwrap(), expected);
        assert_eq!(ordered.run(&[], &x, &[], &w, &dx, &dw).unwrap(), expected);
    }
}
#[test]
fn active_values_never_determine_structure() {
    // Active off-diagonal p:0 must remain even when its value is zero.
    let text = "AXIOMAD 2\ninputs 0 1 2\nmat 0 2 2 l:1:1 p:0 l:0:1 l:1:1\noutput 0";
    let p = Prepared::prepare(text, &[], Policy::Reassociate).unwrap();
    assert_eq!(p.stats().diagonal, 0);
    for a in [0.0, 2.0] {
        let y = p
            .run(&[a], &[3., 5.], &[1.], &[1., 2.], &[0., 0.], &[0., 0.])
            .unwrap();
        assert_eq!(y.value, vec![3. + 5. * a, 5.]);
        assert_eq!(y.gradient, vec![5.]);
        assert_eq!(y.jvp, vec![5., 0.]);
    }
}
#[test]
fn fixed_data_reprepare_and_alias() {
    let t = "AXIOMAD 3\ninputs 1 1 1\ndiag 0 1 d:0,p:0,*\ncopy 0\nadd 0 1\nmul 0 0\noutput 0";
    for d in [2., 3.] {
        let p = Prepared::prepare(t, &[d], Policy::Ordered).unwrap();
        for a in [1., 2.] {
            let y = p.run(&[a], &[4.], &[1.], &[1.], &[0.], &[0.]).unwrap();
            assert_eq!(y.value, vec![(8. * d * a).powi(2)]);
            assert_eq!(y.gradient, vec![128. * d * d * a]);
            assert_eq!(y.hvp, vec![128. * d * d]);
        }
    }
}
#[test]
fn malformed_and_dead_guards() {
    for text in [
        "AXIOMAD 2\ninputs 0 0 1\ndiag 0 1 l:1:1\noutput 0",
        "AXIOMAD 3\ninputs 0 0 2\ndiag 0 1 l:1:1\noutput 0",
        "AXIOMAD 3\ninputs 0 0 2\ncsr 0 2 2 2 0 1 l:1:1 0 1 l:2:1\noutput 0",
        "AXIOMAD 3\ninputs 0 0 2\ncsr 0 2 2 1 2 0 l:1:1\noutput 0",
        "AXIOMAD 3\ninputs 0 0 2\ncsr 0 2 2 1 0 2 l:1:1\noutput 0",
        "AXIOMAD 3\ninputs 0 0 2\nlowrank 0 2 2 1 l:1:1\noutput 0",
        "AXIOMAD 3\ninputs 0 0 2\nkron 0 1 2 0 1\noutput 0",
        "AXIOMAD 3\ninputs 0 0 1\ndiag 0 1 l:1:0\noutput 0",
        "AXIOMAD 3\ninputs 0 0 1\noutput 0\noutput 0",
        "AXIOMAD 3\ninputs 0 0 1\noutput 1",
        "AXIOMAD 3\ninputs 0 0 1000000 1\noutput 0",
    ] {
        assert!(
            Prepared::prepare(text, &[], Policy::Ordered).is_err(),
            "{text}"
        );
    }
    let p = Prepared::prepare(
        "AXIOMAD 3\ninputs 0 0 1\nunary 0 inv\noutput 1",
        &[],
        Policy::Reassociate,
    )
    .unwrap();
    assert!(p.run(&[], &[0.], &[], &[1.], &[0.], &[0.]).is_err());
    assert!(p.run(&[], &[f64::NAN], &[], &[1.], &[0.], &[0.]).is_err());
    assert!(p.run(&[], &[], &[], &[1.], &[], &[0.]).is_err());
}
#[test]
fn zero_width_and_rank() {
    for op in ["mat 0 2 0", "csr 0 2 0 0", "lowrank 0 2 0 0"] {
        let p = Prepared::prepare(
            &format!("AXIOMAD 3\ninputs 0 0 0\n{op}\nsum 0\noutput 0"),
            &[],
            Policy::Reassociate,
        )
        .unwrap();
        assert_eq!(
            p.run(&[], &[], &[], &[1.], &[], &[0.]).unwrap().value,
            vec![0.]
        );
    }
    let p = Prepared::prepare(
        "AXIOMAD 3\ninputs 0 0 0\ndiag 0 0\noutput 0",
        &[],
        Policy::Reassociate,
    )
    .unwrap();
    assert!(p
        .run(&[], &[], &[], &[], &[], &[])
        .unwrap()
        .value
        .is_empty());
}
#[test]
fn certificate_rejects_near_rank_and_fractional_pivot() {
    let mut t = matrix(7, 11, |i, j| ((i + 1) * (j + 1)) as i64);
    // Perturb a rank-one matrix with a noninteger fixed coefficient: no integer certificate.
    t = t.replacen("l:1:1", "l:1000001:1000000", 1);
    let p = Prepared::prepare(&t, &[], Policy::Reassociate).unwrap();
    assert_eq!(p.stats().low_rank + p.stats().kronecker, 0);
    assert_eq!(p.stats().dense, 1);
}
#[test]
fn mixed_fixed_structure_with_active_residual() {
    let n = 24;
    let c = (0..n)
        .flat_map(|i| {
            (0..n).map(move |j| {
                if j < 20 {
                    format!("l:{}:1", (i + 1) * (j + 1))
                } else if j == 20 + i % 4 {
                    "p:0,p:0,*".into()
                } else {
                    "l:0:1".into()
                }
            })
        })
        .collect::<Vec<_>>()
        .join(" ");
    let text =
        format!("AXIOMAD 2\ninputs 0 1 {n}\nmat 0 {n} {n} {c}\nunary 0 square\nsum 0\noutput 0");
    let fast = Prepared::prepare(&text, &[], Policy::Reassociate).unwrap();
    assert_eq!(fast.stats().mixed_splits, 1, "{:?}", fast.stats());
    assert_eq!(fast.stats().low_rank, 1);
    assert_eq!(fast.stats().sparse, 1);
    let slow = Scalar::prepare(&text, &[]).unwrap();
    for a in [0., 1., 2.] {
        let x = vec![1.; n];
        let dx = vec![2.; n];
        assert_eq!(
            fast.run(&[a], &x, &[1.], &[1.], &dx, &[0.]).unwrap(),
            slow.run(&[a], &x, &[1.], &[1.], &dx, &[0.]).unwrap()
        );
    }
}
#[test]
fn lean_generated_wire() {
    let p = Prepared::prepare(
        include_str!("../../fixtures/structured.axd"),
        &[],
        Policy::Ordered,
    )
    .unwrap();
    let r = p
        .run(
            &[],
            &[1., 2., -1., 3.],
            &[],
            &[2., -1., 0., 1.],
            &[0., 1., -1., 2.],
            &[1., 0., 1., -1.],
        )
        .unwrap();
    assert_eq!(r.value, vec![647., 562., 928., 812.]);
    assert_eq!(r.jvp, vec![439., 374., 626., 538.]);
    assert_eq!(r.input_gradient, vec![-206., 42., 332., 666.]);
    assert_eq!(r.input_hvp, vec![-112., 21., 148., 327.]);
}
#[test]
fn compact_large_operator_does_not_expand() {
    let m = 10_000;
    let n = 12_000;
    let c = vec!["l:1:1"; m + n].join(" ");
    let t = format!("AXIOMAD 3\ninputs 0 0 {n}\nlowrank 0 {m} {n} 1 {c}\noutput 0");
    let p = Prepared::prepare(&t, &[], Policy::Ordered).unwrap();
    assert_eq!(p.stats().stored_coefficients, m + n);
    assert_eq!(p.stats().matvec_terms, m + n);
    let y = p
        .run(
            &[],
            &vec![1.; n],
            &[],
            &vec![1.; m],
            &vec![2.; n],
            &vec![3.; m],
        )
        .unwrap();
    assert!(y.value.iter().all(|&x| x == n as f64));
    assert!(y.jvp.iter().all(|&x| x == 2. * n as f64));
    assert!(y.input_gradient.iter().all(|&x| x == m as f64));
    assert!(y.input_hvp.iter().all(|&x| x == 3. * m as f64));
}
#[test]
fn reassociation_is_not_a_numerical_certificate() {
    let t = matrix(8, 8, |_, _| 3);
    let x = [1e16, 1., -1e16, 0., 0., 0., 0., 0.];
    let run = |policy| {
        Prepared::prepare(&t, &[], policy)
            .unwrap()
            .run(&[], &x, &[], &[1.; 8], &[0.; 8], &[0.; 8])
            .unwrap()
    };
    let ordered = run(Policy::default());
    let fast = run(Policy::Reassociate);
    // The true real answer is 3. Both permitted f64 orders lose information.
    assert_eq!(ordered.value, vec![4.; 8]);
    assert_eq!(fast.value, vec![0.; 8]);
}
#[test]
fn forward_only_agrees_with_mixed_execution() {
    let p = Prepared::prepare(
        include_str!("../../fixtures/structured.axd"),
        &[],
        Policy::Ordered,
    )
    .unwrap();
    let (value, jvp) = p
        .value_and_jvp(&[], &[1., 2., -1., 3.], &[], &[0., 1., -1., 2.])
        .unwrap();
    assert_eq!(value, vec![647., 562., 928., 812.]);
    assert_eq!(jvp, vec![439., 374., 626., 538.]);
    assert!(p.value_and_jvp(&[], &[1.], &[], &[0.]).is_err());
}
