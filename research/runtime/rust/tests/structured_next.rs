use axiomad_v2::structured::{Kernel, Policy, Prepared, Workspace};
use axiomad_v2::{Output, Prepared as Scalar};

fn assert_bits(a: &Output, b: &Output) {
    for (a, b) in [
        (&a.value, &b.value),
        (&a.jvp, &b.jvp),
        (&a.gradient, &b.gradient),
        (&a.hvp, &b.hvp),
        (&a.input_gradient, &b.input_gradient),
        (&a.input_hvp, &b.input_hvp),
    ] {
        assert_eq!(a.len(), b.len());
        for (&x, &y) in a.iter().zip(b) {
            assert_eq!(x.to_bits(), y.to_bits(), "{x} vs {y}");
        }
    }
}
fn p(t: &str) -> Prepared {
    Prepared::prepare(t, &[], Policy::Ordered).unwrap()
}
fn wire(n: usize, op: &str) -> String {
    format!("AXIOMAD 3\ninputs 0 2 {n}\n{op}\nunary 0 square\nsum 0\noutput 0")
}

#[test]
fn packed_band_and_block_exact() {
    let (a, b, c, d, e, f) = ("p:0", "p:1", "l:2:1", "l:3:1", "p:0,p:1,*", "l:-1:1");
    let z = "l:0:1";
    for (n, op, m, dense) in [
        (
            3,
            format!("band 0 3 3 1 0 {a} {b} {c} {d} {e}"),
            3,
            vec![a, z, z, b, c, z, z, d, e],
        ),
        (
            3,
            format!("tri 0 3 upper {a} {b} {c} {d} {e} {f}"),
            3,
            vec![a, b, c, z, d, e, z, z, f],
        ),
        (
            3,
            format!("tri 0 3 lower {a} {b} {c} {d} {e} {f}"),
            3,
            vec![a, z, z, b, c, z, d, e, f],
        ),
        (
            3,
            format!("block 0 2 2 1 1 2 {a} {b} {c} {d}"),
            3,
            vec![a, z, z, b, z, z, z, c, d],
        ),
        (
            2,
            format!("band 0 4 2 1 0 {a} {b} {c} {d}"),
            4,
            vec![a, z, b, c, z, d, z, z],
        ),
        (0, "block 0 0".into(), 0, vec![]),
    ] {
        let t = wire(n, &op);
        let ref_t = format!(
            "AXIOMAD 2\ninputs 0 2 {n}\nmat 0 {m} {n}{}{}\nunary 0 square\nsum 0\noutput 0",
            if dense.is_empty() { "" } else { " " },
            dense.join(" ")
        );
        let x = vec![2.; n];
        let dx = vec![3.; n];
        let expect = Scalar::prepare(&ref_t, &[])
            .unwrap()
            .run(&[2., 3.], &x, &[1., 2.], &[1.], &dx, &[2.])
            .unwrap();
        let plan = p(&t);
        assert_eq!(
            plan.run(&[2., 3.], &x, &[1., 2.], &[1.], &dx, &[2.])
                .unwrap(),
            expect,
            "{op}"
        );
    }
}
#[test]
fn batch_lanes_and_simd() {
    for outer in [1, 3] {
        for inner in [1, 2, 3, 4, 5, 8, 17] {
            let n = outer * 3 * inner;
            let m = outer * 2 * inner;
            let co = ["p:0", "l:2:1", "p:1", "l:-1:1", "p:1,p:0,*", "l:3:1"];
            let op = format!("batchmat 0 2 3 {outer} {inner} {}", co.join(" "));
            let t = wire(n, &op);
            let mut dense = vec!["l:0:1"; m * n];
            for b in 0..outer {
                for i in 0..2 {
                    for j in 0..3 {
                        for lane in 0..inner {
                            dense[((b * 2 + i) * inner + lane) * n + (b * 3 + j) * inner + lane] =
                                co[i * 3 + j];
                        }
                    }
                }
            }
            let ref_t = format!(
                "AXIOMAD 2\ninputs 0 2 {n}\nmat 0 {m} {n} {}\nunary 0 square\nsum 0\noutput 0",
                dense.join(" ")
            );
            let x = (0..n)
                .map(|i| (i % 7) as f64 / 4. - 0.5)
                .collect::<Vec<_>>();
            let dx = (0..n)
                .map(|i| (i % 5) as f64 / 8. - 0.25)
                .collect::<Vec<_>>();
            let expect = Scalar::prepare(&ref_t, &[])
                .unwrap()
                .run(&[1.5, -2.], &x, &[0.5, 1.], &[1.], &dx, &[2.])
                .unwrap();
            let plan = p(&t);
            let mut ws = Workspace::default();
            let scalar = plan
                .run_with_workspace(
                    &mut ws,
                    Kernel::Scalar,
                    &[1.5, -2.],
                    &x,
                    &[0.5, 1.],
                    &[1.],
                    &dx,
                    &[2.],
                )
                .unwrap();
            assert_eq!(*scalar, expect);
            let avx = plan
                .run_with_workspace(
                    &mut ws,
                    Kernel::Auto,
                    &[1.5, -2.],
                    &x,
                    &[0.5, 1.],
                    &[1.],
                    &dx,
                    &[2.],
                )
                .unwrap();
            assert_bits(avx, &expect);
            assert_eq!(plan.stats().stored_coefficients, 6);
        }
    }
}
#[test]
fn invalid_packed_shapes() {
    for t in [
        "band 0 2 2 1 0 l:1:1",
        "tri 0 2 left l:1:1 l:1:1 l:1:1",
        "tri 0 2 upper l:1:1",
        "block 0 1 2 0",
        "block 0 2 1 1 1 1 l:1:1",
        "batchmat 0 1 2 0 1 l:1:1 l:1:1",
        "batchmat 0 1 2 1 2 l:1:1 l:1:1",
        "band 0 1000000 1000000 1000000 1000000",
    ] {
        assert!(
            Prepared::prepare(&wire(2, t), &[], Policy::Ordered).is_err(),
            "{t}"
        );
    }
}
#[test]
fn checkpoint_replay_and_workspace_recovery() {
    let text="AXIOMAD 3\ninputs 0 2 3 3\ndiag 0 3 p:0 p:1 p:0,p:1,*\nadd 0 2\nmul 0 1\nunary 0 square\nadd 0 3\nsum 0\noutput 0";
    let plan = p(text);
    let x = [1., 2., 3., 4., 5., 6.];
    let dx = [-1., 2., 3., 0., 1., 0.];
    let mut ws = Workspace::default();
    for i in 0..50 {
        let q = [i as f64 / 10., -0.7];
        let dq = [1.1, 0.2];
        let expect = plan.run(&q, &x, &dq, &[2.], &dx, &[0.3]).unwrap();
        assert_bits(
            plan.run_with_workspace(&mut ws, Kernel::Scalar, &q, &x, &dq, &[2.], &dx, &[0.3])
                .unwrap(),
            &expect,
        );
        let cap = ws.dual_capacity();
        assert!(plan
            .run_with_workspace(&mut ws, Kernel::Scalar, &q, &[], &dq, &[2.], &[], &[0.3])
            .is_err());
        assert_bits(
            plan.run_with_workspace(&mut ws, Kernel::Scalar, &q, &x, &dq, &[2.], &dx, &[0.3])
                .unwrap(),
            &expect,
        );
        assert_eq!(ws.dual_capacity(), cap);
        for b in [1, 2, 3, 7, usize::MAX] {
            let (r, s) = plan
                .run_checkpointed(b, Kernel::Scalar, &q, &x, &dq, &[2.], &dx, &[0.3])
                .unwrap();
            assert_bits(&r, &expect);
            assert_eq!(s.replayed_instructions, 6);
        }
        let (v, d) = plan.value_and_jvp(&q, &x, &dq, &dx).unwrap();
        assert_eq!(v, expect.value);
        assert_eq!(d, expect.jvp);
    }
    let guard = p("AXIOMAD 3\ninputs 0 0 1\nunary 0 log\noutput 1");
    assert!(guard
        .run_checkpointed(1, Kernel::Scalar, &[], &[-1.], &[], &[1.], &[0.], &[0.])
        .is_err());
    assert!(guard.value_and_jvp(&[], &[-1.], &[], &[0.]).is_err());
    assert!(guard
        .run_with_workspace(&mut ws, Kernel::Auto, &[], &[-1.], &[], &[1.], &[0.], &[0.])
        .is_err());
    let identity = p("AXIOMAD 3\ninputs 0 0 1\noutput 0");
    let expect = identity.run(&[], &[3.], &[], &[2.], &[1.], &[4.]).unwrap();
    assert_bits(
        identity
            .run_with_workspace(&mut ws, Kernel::Auto, &[], &[3.], &[], &[2.], &[1.], &[4.])
            .unwrap(),
        &expect,
    );
    assert_bits(
        &identity
            .run_checkpointed(10, Kernel::Auto, &[], &[3.], &[], &[2.], &[1.], &[4.])
            .unwrap()
            .0,
        &expect,
    );
}
#[test]
fn memory_replay_chain() {
    let t = format!(
        "AXIOMAD 3\ninputs 0 0 64\n{}\noutput 0",
        vec!["unary 0 neg"; 300].join("\n")
    );
    let plan = p(&t);
    let x = vec![1.; 64];
    let d = vec![2.; 64];
    let seed = vec![3.; 64];
    let sd = vec![4.; 64];
    let r = plan.run(&[], &x, &[], &seed, &d, &sd).unwrap();
    let (s, metrics) = plan
        .run_checkpointed(17, Kernel::Auto, &[], &x, &[], &seed, &d, &sd)
        .unwrap();
    assert_bits(&s, &r);
    assert_eq!(metrics.replayed_instructions, 300);
    assert!(
        metrics.peak_primal_slots < plan.stats().vector_slots / 4,
        "{metrics:?}"
    );
}
#[test]
fn row_runs_recognized() {
    let n = 16usize;
    let c = (0..n)
        .flat_map(|i| (0..n).map(move |j| if i.abs_diff(j) <= 2 { "l:2:1" } else { "l:0:1" }))
        .collect::<Vec<_>>();
    let t = format!(
        "AXIOMAD 3\ninputs 0 0 {n}\nmat 0 {n} {n} {}\noutput 0",
        c.join(" ")
    );
    let plan = Prepared::prepare(&t, &[], Policy::Reassociate).unwrap();
    assert_eq!(plan.stats().row_runs, 1, "{:?}", plan.stats());
}
#[test]
fn adaptive_calibration_respects_sample_and_cost() {
    use axiomad_v2::structured::{AdaptivePrepared, Backend, Sample};
    let t="AXIOMAD 2\ninputs 0 2 3\nmat 0 2 3 p:0 l:2:1 l:0:1 p:1 l:0:1 l:3:1\nunary 0 square\nsum 0\noutput 0";
    let s = Sample {
        parameters: &[2., 3.],
        inputs: &[1., 2., 3.],
        direction: &[0., 1.],
        seed: &[1.],
        input_direction: &[0., 1., 0.],
        seed_direction: &[0.],
    };
    let expect = Prepared::prepare(t, &[], Policy::Ordered)
        .unwrap()
        .run(
            s.parameters,
            s.inputs,
            s.direction,
            s.seed,
            s.input_direction,
            s.seed_direction,
        )
        .unwrap();
    let mut a = AdaptivePrepared::calibrate(t, &[], &s, 10000, 5, 0., 0.).unwrap();
    assert_eq!(a.measurements().len(), 3);
    let costs = a
        .measurements()
        .iter()
        .filter_map(|m| m.warm_ns.map(|w| (m.backend, m.prepare_ns + 10000 * w)))
        .collect::<Vec<_>>();
    let (_, cost) = costs.iter().find(|(b, _)| *b == a.backend()).unwrap();
    assert!(costs.iter().all(|(_, c)| cost <= c));
    assert_eq!(a.run(&s).unwrap(), expect);
    assert!(AdaptivePrepared::calibrate(t, &[], &s, 0, 5, 0., 0.).is_err());
    // Exact rank-one identity does not preserve rounding at this sample.
    let t = format!(
        "AXIOMAD 3\ninputs 0 0 8\nmat 0 8 8 {}\noutput 0",
        vec!["l:3:1"; 64].join(" ")
    );
    let s = Sample {
        parameters: &[],
        inputs: &[1e16, 1., -1e16, 0., 0., 0., 0., 0.],
        direction: &[],
        seed: &[1.; 8],
        input_direction: &[0.; 8],
        seed_direction: &[0.; 8],
    };
    let a = AdaptivePrepared::calibrate(&t, &[], &s, 100, 3, 0., 0.).unwrap();
    assert_eq!(a.measurements().len(), 3);
    assert_ne!(a.backend(), Backend::ReassociatedVector);
    assert!(a.measurements()[1].rejected.is_some());
}
