use axiomad_v2::structured::{Kernel, Policy, Prepared, Workspace};

fn prep(text: &str) -> Prepared {
    Prepared::prepare(text, &[], Policy::Ordered).unwrap()
}

#[test]
fn gather_and_scatter_repeated_indices() {
    let p = prep("AXIOMAD 3\ninputs 0 0 3\ngather 0 2 0 2 1\nscatter 0 4 1 0 1 3\noutput 0");
    let r = p
        .run(
            &[],
            &[1., 2., 3.],
            &[],
            &[4., 5., 6., 7.],
            &[2., 3., 4.],
            &[1., 2., 3., 4.],
        )
        .unwrap();
    assert_eq!(r.value, [1., 6., 0., 2.]);
    assert_eq!(r.jvp, [2., 8., 0., 3.]);
    assert_eq!(r.input_gradient, [4., 7., 10.]);
    assert_eq!(r.input_hvp, [1., 4., 4.]);
    let b = prep("AXIOMAD 3\ninputs 0 0 1\nbroadcast 0 4\nsum 0\noutput 0");
    assert_eq!(
        b.run(&[], &[2.], &[], &[3.], &[1.], &[1.])
            .unwrap()
            .input_gradient,
        [12.]
    );
}
#[test]
fn solve_residual_and_pullback() {
    // A=[[a,0],[b,c]], b_rhs=[6, 7]. Evaluate at a=2,b=1,c=4.
    let p = prep("AXIOMAD 3\ninputs 0 3 2\ntrisolve 0 2 lower p:0 p:1 p:2\noutput 0");
    let q = [2., 1., 4.];
    let x = [6., 7.];
    let dq = [1., 2., 3.];
    let dx = [2., -1.];
    let w = [2., 3.];
    let dw = [1., -1.];
    let r = p.run(&q, &x, &dq, &w, &dx, &dw).unwrap();
    assert_eq!(r.value, [3., 1.]);
    assert_eq!(r.jvp, [-0.5, -2.375]);
    assert_eq!(r.input_gradient, [0.625, 0.75]);
    assert_eq!(r.gradient, [-1.875, -2.25, -0.75]);
    let lhs = r.jvp.iter().zip(w).map(|(a, b)| a * b).sum::<f64>();
    let rhs = r
        .gradient
        .iter()
        .zip(dq)
        .chain(r.input_gradient.iter().zip(dx))
        .map(|(a, b)| a * b)
        .sum::<f64>();
    assert_eq!(lhs, rhs);
    for block in [1, 2, 10] {
        assert_eq!(
            p.run_checkpointed(block, Kernel::Scalar, &q, &x, &dq, &w, &dx, &dw)
                .unwrap()
                .0,
            r
        );
    }
    let mut ws = Workspace::default();
    assert!(p
        .run_with_workspace(
            &mut ws,
            Kernel::Scalar,
            &[0., 1., 4.],
            &x,
            &dq,
            &w,
            &dx,
            &dw
        )
        .is_err());
    assert_eq!(
        *p.run_with_workspace(&mut ws, Kernel::Scalar, &q, &x, &dq, &w, &dx, &dw)
            .unwrap(),
        r
    );
    let upper = prep("AXIOMAD 3\ninputs 0 3 2\ntrisolve 0 2 upper p:0 p:1 p:2\noutput 0");
    assert_eq!(
        upper.run(&q, &[7., 4.], &dq, &w, &dx, &dw).unwrap().value,
        [3., 1.]
    );
}
#[test]
fn reject_malformed_new_instructions() {
    for op in [
        "gather 0 3",
        "gather 0 -1",
        "gather 0 1\t2",
        "broadcast 0 4",
        "scatter 0 2 0 1",
        "scatter 0 2 0 1 2",
        "trisolve 0 3 lower l:1:1",
        "trisolve 0 2 upper l:1:1 l:1:1 l:1:1",
        "trisolve 0 3 left l:1:1 l:1:1 l:1:1 l:1:1 l:1:1 l:1:1",
    ] {
        assert!(
            Prepared::prepare(
                &format!("AXIOMAD 3\ninputs 0 0 3\n{op}\noutput 0"),
                &[],
                Policy::Ordered
            )
            .is_err(),
            "{op}"
        );
    }
    let dead = prep("AXIOMAD 3\ninputs 0 0 1\ntrisolve 0 1 lower l:0:1\noutput 1");
    assert!(dead.value_and_jvp(&[], &[1.], &[], &[0.]).is_err());
}

#[test]
fn multi_point_adaptive_v3() {
    use axiomad_v2::structured::{AdaptivePrepared, Backend, Sample};
    let t = format!(
        "AXIOMAD 3\ninputs 0 0 8\nmat 0 8 8 {}\noutput 0",
        vec!["l:3:1"; 64].join(" ")
    );
    let benign = Sample {
        parameters: &[],
        inputs: &[1.; 8],
        direction: &[],
        seed: &[1.; 8],
        input_direction: &[0.; 8],
        seed_direction: &[0.; 8],
    };
    let cancellation = Sample {
        inputs: &[1e16, 1., -1e16, 0., 0., 0., 0., 0.],
        ..benign
    };
    let samples = [benign, cancellation];
    let mut a = AdaptivePrepared::calibrate_samples(&t, &[], &samples, 100, 3, 0., 0.).unwrap();
    assert_eq!(a.measurements().len(), 3);
    assert!(a
        .measurements()
        .iter()
        .any(|m| m.backend == Backend::ScalarV3));
    assert!(a
        .measurements()
        .iter()
        .find(|m| m.backend == Backend::ReassociatedVector)
        .unwrap()
        .rejected
        .is_some());
    for s in &samples {
        let want = prep(&t)
            .run(
                s.parameters,
                s.inputs,
                s.direction,
                s.seed,
                s.input_direction,
                s.seed_direction,
            )
            .unwrap();
        assert_eq!(a.run(s).unwrap(), want);
    }
}

#[test]
fn parser_mutations_no_panic() {
    let source="AXIOMAD 3\ninputs 0 0 3\ngather 0 2 0 1\nscatter 0 3 2 0 2\ntrisolve 0 3 lower l:2:1 l:1:1 l:3:1 l:1:1 l:2:1 l:4:1\noutput 0";
    let original = source.as_bytes();
    let alphabet = b"0123456789-+:, \n\txyz";
    let mut state = 12345u64;
    for i in 0..1500 {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        let mut bytes = original.to_vec();
        let pos = (state as usize) % bytes.len();
        match i % 3 {
            0 => {
                bytes.remove(pos);
            }
            1 => bytes[pos] = alphabet[(state >> 32) as usize % alphabet.len()],
            _ => bytes.insert(pos, alphabet[(state >> 32) as usize % alphabet.len()]),
        }
        let text = String::from_utf8(bytes).unwrap();
        if let Ok(p) = Prepared::prepare(&text, &[], Policy::Ordered) {
            // Valid mutations can change shapes; use checked public API.
            let _ = p.run(&[], &[1., 2., 3.], &[], &[1., 2., 3.], &[0.; 3], &[0.; 3]);
        }
    }
}
