use axiomad::{
    Backend, CompileOptions, Error, ExecutionPolicy as Policy, Graph, Method, Operation, Plan,
    Shape, ValueGradient,
};

fn near(a: f64, b: f64) {
    assert!((a - b).abs() <= 2e-12 * (1. + b.abs()), "{a} != {b}");
}
fn close(a: &[f64], b: &[f64]) {
    assert_eq!(a.len(), b.len());
    for (&x, &y) in a.iter().zip(b) {
        near(x, y);
    }
}

#[test]
fn scalar_api_matches_polynomial_and_all_bulk_policies() {
    // f(x,y;k) = k*x^2 + x*y - y. k is fixed in differentiation.
    // Declare later inputs after instructions to exercise both adapters' remapping.
    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar).unwrap();
    let xx = g.square(x).unwrap();
    let k = g.data(Shape::Scalar).unwrap();
    let t = g.mul(k, xx).unwrap();
    let y = g.variable(Shape::Scalar).unwrap();
    let xy = g.mul(x, y).unwrap();
    let z = g.add(t, xy).unwrap();
    let z = g.sub(z, y).unwrap();
    let dead = g.variable(Shape::Scalar).unwrap();
    g.square(dead).unwrap();
    let configs = [
        CompileOptions::default(),
        CompileOptions::bulk(Policy::Fast),
        CompileOptions::bulk(Policy::Checked),
        CompileOptions::bulk(Policy::IntegerChecked),
    ];
    for opts in configs {
        let plan = g.compile_with(z, opts).unwrap();
        assert_eq!(plan.input_len(), 4);
        assert_eq!(plan.active_len(), 3);
        assert_eq!(
            plan.inputs()
                .iter()
                .map(|v| v.active_offset)
                .collect::<Vec<_>>(),
            [Some(0), None, Some(1), Some(2)]
        );
        let mut ws = plan.workspace().unwrap();
        for (x, k, y) in [(2., 3., 4.), (-1., 2., 3.), (0., 4., -2.)] {
            let input = [x, k, y, 1.];
            let expect_v = k * x * x + x * y - y;
            let expect_g = [2. * k * x + y, x - 1., 0.];
            let expect_h = [2. * k * 2. - 3., 2., 0.];
            close(&ws.value(&input).unwrap(), &[expect_v]);
            let r = ws.value_and_grad(&input).unwrap();
            near(r.value, expect_v);
            close(&r.gradient, &expect_g);
            let h = ws.hvp(&input, &[2., -3., 8.]).unwrap();
            near(h.value, expect_v);
            close(&h.gradient, &expect_g);
            close(&h.product, &expect_h);
            if plan.supports(Method::Jvp) {
                let j = ws.jvp(&input, &[2., -3., 8.]).unwrap();
                close(&j.value, &[expect_v]);
                close(&j.tangent, &[2. * expect_g[0] - 3. * expect_g[1]]);
                close(
                    &ws.vjp(&input, &[2.]).unwrap().gradient,
                    &[2. * expect_g[0], 2. * expect_g[1], 0.],
                );
            } else {
                assert_eq!(
                    ws.jvp(&input, &[2., -3., 8.]),
                    Err(Error::UnsupportedMethod(Method::Jvp))
                );
            }
        }
        let keep = ws.value_and_grad(&[2., 3., 4., 1.]).unwrap();
        assert!(ws.value_and_grad(&[f64::NAN, 3., 4., 1.]).is_err());
        assert!(ws.hvp(&[2., 3., 4., 1.], &[1.]).is_err());
        assert_eq!(ws.value_and_grad(&[2., 3., 4., 1.]).unwrap(), keep);
    }
}

#[test]
fn vector_outputs_and_seeded_derivatives() {
    // f_i = s * (x_i + c_i)^2; c is owned fixed data.
    let mut g = Graph::new();
    let mut c = [1., -2., 3.];
    let fixed = g.constant(Shape::Vector(3), &c).unwrap();
    c.fill(99.);
    let x = g.variable(Shape::Vector(3)).unwrap();
    let a = g.add(x, fixed).unwrap();
    let q = g.square(a).unwrap();
    let s = g.variable(Shape::Scalar).unwrap();
    let z = g.scale(s, q).unwrap();
    let plan = g.compile(z).unwrap();
    assert_eq!(plan.output_shape(), Shape::Vector(3));
    assert!(plan.supports(Method::Jvp));
    assert!(plan.supports(Method::Vjp));
    assert!(!plan.supports(Method::Gradient));
    assert!(!plan.supports(Method::Hvp));
    let input = [1., 5., -1., 2.];
    let mut w = plan.workspace().unwrap();
    let j = w.jvp(&input, &[1., -2., 3., 4.]).unwrap();
    close(&j.value, &[8., 18., 8.]);
    close(&j.tangent, &[24., 12., 40.]);
    let v = w.vjp(&input, &[2., -1., 3.]).unwrap();
    close(&v.value, &j.value);
    close(&v.gradient, &[16., -12., 24., 11.]);
    // Duality <Jv,w> = <v,J^T w>.
    near(
        j.tangent
            .iter()
            .zip([2., -1., 3.])
            .map(|(a, b)| a * b)
            .sum(),
        v.gradient
            .iter()
            .zip([1., -2., 3., 4.])
            .map(|(a, b)| a * b)
            .sum(),
    );
    assert_eq!(
        w.grad(&input),
        Err(Error::UnsupportedMethod(Method::Gradient))
    );
    assert_eq!(
        w.hvp(&input, &[0.; 4]),
        Err(Error::UnsupportedMethod(Method::Hvp))
    );
    assert!(w.vjp(&input, &[1.]).is_err());
    // V4 still rejects this particular graph because its Square operation
    // is scalar-only, not because vector outputs are unsupported.
    assert!(g
        .compile_with(z, CompileOptions::bulk(Policy::Fast))
        .is_err());
    assert!(g
        .compile_with(z, CompileOptions::bulk(Policy::Certified))
        .is_err());
}

#[test]
fn fixed_matrix_gather_scatter_and_repeated_lanes() {
    let mut g = Graph::new();
    let x = g.variable(Shape::Vector(2)).unwrap();
    let a = g.matvec(x, 2, &[1., 2., 3., 4.]).unwrap();
    let b = g.gather(a, &[1, 0, 1]).unwrap();
    let c = g.scatter(b, 2, &[0, 0, 1]).unwrap();
    let p = g.compile(c).unwrap();
    let mut w = p.workspace().unwrap();
    let j = w.jvp(&[2., 3.], &[1., -1.]).unwrap();
    close(&j.value, &[26., 18.]);
    close(&j.tangent, &[-2., -1.]);
    close(&w.vjp(&[2., 3.], &[2., -1.]).unwrap().gradient, &[5., 8.]);
    let z = g.sum(a).unwrap();
    for config in [
        CompileOptions::default(),
        CompileOptions::bulk(Policy::Fast),
    ] {
        // Entire graph is validated, so the bulk plan rejects the dead gather/scatter.
        if config.backend == Backend::BulkV4 {
            assert!(g.compile_with(z, config).is_err());
        } else {
            close(
                &g.compile_with(z, config)
                    .unwrap()
                    .workspace()
                    .unwrap()
                    .grad(&[2., 3.])
                    .unwrap(),
                &[4., 6.],
            );
        }
    }
}

#[test]
fn elementary_scalar_expression() {
    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar).unwrap();
    let y = g.variable(Shape::Scalar).unwrap();
    let a = g.square(x).unwrap();
    let b = g.exp(y).unwrap();
    let c = g.add(a, b).unwrap();
    let z = g.log(c).unwrap();
    let p = g.compile(z).unwrap();
    let mut w = p.workspace().unwrap();
    for (x, y) in [(2.0_f64, 0.3_f64), (-0.2, 1.3), (0., -2.)] {
        let t = y.exp();
        let d = x * x + t;
        let grad = [2. * x / d, t / d];
        let hxx = 2. / d - 4. * x * x / (d * d);
        let hxy = -2. * x * t / (d * d);
        let hyy = t / d - t * t / (d * d);
        let r = w.hvp(&[x, y], &[2., -3.]).unwrap();
        near(r.value, d.ln());
        close(&r.gradient, &grad);
        close(&r.product, &[2. * hxx - 3. * hxy, 2. * hxy - 3. * hyy]);
    }
}

#[test]
fn bulk_packed_arithmetic_and_policy_gates() {
    for (op, input, direction, expected, gradient, hvp) in [
        (
            Operation::DividePacked,
            vec![6., 2.],
            vec![1., 2.],
            3.,
            vec![0.5, -1.5],
            vec![-0.5, 2.75],
        ),
        (
            Operation::FmaPacked,
            vec![2., 3., 4.],
            vec![1., 2., 3.],
            10.,
            vec![3., 2., 1.],
            vec![2., 1., 0.],
        ),
    ] {
        let mut g = Graph::new();
        let x = g.variable(Shape::Vector(input.len())).unwrap();
        let y = g.unary(op, x).unwrap();
        assert!(
            matches!(g.compile(y), Err(Error::UnsupportedOperation { operation, .. }) if operation == op)
        );
        for policy in [Policy::Fast, Policy::Checked, Policy::IntegerChecked] {
            let p = g.compile_with(y, CompileOptions::bulk(policy)).unwrap();
            let h = p.workspace().unwrap().hvp(&input, &direction).unwrap();
            near(h.value, expected);
            close(&h.gradient, &gradient);
            close(&h.product, &hvp);
        }
        let certified = g
            .compile_with(y, CompileOptions::bulk(Policy::Certified))
            .unwrap();
        assert!(certified.supports(Method::CertifiedHvp));
        assert!(!certified.supports(Method::Hvp));
        assert!(matches!(
            certified.workspace(),
            Err(Error::VerifierRequired)
        ));
    }
    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar).unwrap();
    let y = g.sqrt(x).unwrap();
    for policy in [Policy::Fast, Policy::Checked, Policy::IntegerChecked] {
        let p = g.compile_with(y, CompileOptions::bulk(policy)).unwrap();
        let mut w = p.workspace().unwrap();
        let h = w.hvp(&[4.], &[1.]).unwrap();
        near(h.value, 2.);
        close(&h.gradient, &[0.25]);
        close(&h.product, &[-1. / 32.]);
        assert!(w.hvp(&[0.], &[1.]).is_err());
        assert!(w.hvp(&[4.], &[1.]).is_ok());
    }
}

#[test]
fn invalid_graphs_and_capability_errors() {
    let mut g = Graph::new();
    let mut other = Graph::new();
    let a = g.variable(Shape::Scalar).unwrap();
    let b = other.variable(Shape::Scalar).unwrap();
    assert_eq!(g.add(a, b), Err(Error::ForeignNode));
    assert!(matches!(g.compile(b), Err(Error::ForeignNode)));
    let c = g.variable(Shape::Vector(1)).unwrap();
    assert!(g.add(a, c).is_err());
    assert!(g.variable(Shape::Vector(0)).is_err());
    assert!(g.variable(Shape::Vector(usize::MAX)).is_err());
    assert!(g.literal(f64::INFINITY).is_err());
    assert!(g.constant(Shape::Vector(2), &[1.]).is_err());
    assert!(g.gather(c, &[1]).is_err());
    assert!(g.scatter(c, 1, &[1]).is_err());
    assert!(g.matvec(c, usize::MAX, &[]).is_err());
    assert!(g.binary(Operation::Sum, a, a).is_err());
    assert!(g.unary(Operation::Add, a).is_err());
    assert!(g.scale(c, a).is_err());
    assert!(g.divide_packed(c).is_err());
    assert!(matches!(
        g.compile_with(
            a,
            CompileOptions {
                policy: Policy::Certified,
                ..CompileOptions::default()
            }
        ),
        Err(Error::UnsupportedPolicy { .. })
    ));
    // V4 scalar-only unary restrictions are validated before lowering.
    g.neg(c).unwrap();
    assert!(matches!(
        g.compile_with(a, CompileOptions::bulk(Policy::Fast)),
        Err(Error::UnsupportedOperation {
            operation: Operation::Neg,
            ..
        })
    ));
    let mut g = Graph::new();
    let x = g.variable(Shape::Vector(2)).unwrap();
    let y = g.softmax(x).unwrap();
    let z = g.sum(y).unwrap();
    assert!(g
        .compile_with(z, CompileOptions::bulk(Policy::Fast))
        .is_ok());
    for policy in [Policy::Checked, Policy::IntegerChecked, Policy::Certified] {
        assert!(matches!(
            g.compile_with(z, CompileOptions::bulk(policy)),
            Err(Error::UnsupportedOperation {
                operation: Operation::Softmax,
                ..
            })
        ));
    }
}

#[test]
fn input_and_literal_outputs_and_no_active_lanes() {
    let mut g = Graph::new();
    let a = g.literal(-0.).unwrap();
    let b = g.data(Shape::Scalar).unwrap();
    let z = g.square(b).unwrap();
    for config in [
        CompileOptions::default(),
        CompileOptions::bulk(Policy::Fast),
        CompileOptions::bulk(Policy::Checked),
        CompileOptions::bulk(Policy::IntegerChecked),
    ] {
        let p = g.compile_with(a, config).unwrap();
        let mut w = p.workspace().unwrap();
        let r = w.value_and_grad(&[2.]).unwrap();
        assert_eq!(r.value.to_bits(), (-0.0_f64).to_bits());
        assert!(r.gradient.is_empty());
        assert!(w.hvp(&[2.], &[]).unwrap().product.is_empty());
        let p = g.compile_with(z, config).unwrap();
        assert_eq!(
            p.workspace().unwrap().value_and_grad(&[2.]).unwrap(),
            ValueGradient {
                value: 4.,
                gradient: vec![]
            }
        );
    }
    let mut g = Graph::new();
    let a = g.literal(2.).unwrap();
    let p = g.compile(a).unwrap();
    assert_eq!(p.workspace().unwrap().value(&[]).unwrap(), [2.]);
    let x = g.variable(Shape::Scalar).unwrap();
    let p = g.compile(x).unwrap();
    let mut w = p.workspace().unwrap();
    assert_eq!(
        w.value_and_grad(&[3.]).unwrap(),
        ValueGradient {
            value: 3.,
            gradient: vec![1.]
        }
    );
    close(&w.hvp(&[3.], &[7.]).unwrap().product, &[0.]);
}

#[test]
fn plan_is_immutable_and_shareable_across_threads() {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<Plan>();
    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar).unwrap();
    let y = g.square(x).unwrap();
    let p = g.compile(y).unwrap();
    // Appending nodes cannot change a compiled plan.
    g.variable(Shape::Vector(2)).unwrap();
    std::thread::scope(|s| {
        for i in 1..=8 {
            let p = &p;
            s.spawn(move || {
                let x = i as f64;
                let mut ws = p.workspace().unwrap();
                let r = ws.hvp(&[x], &[3.]).unwrap();
                assert_eq!(r.value, x * x);
                assert_eq!(r.gradient, [2. * x]);
                assert_eq!(r.product, [6.]);
            });
        }
    });
}

#[test]
fn registry_matches_compile_and_execution_for_every_operation() {
    // Each operation is constructed with an admitted shape. Reduce vector
    // results to a scalar so the check covers V4's actual output restriction.
    use Operation::*;
    for &op in Operation::ALL {
        let mut g = Graph::new();
        let a = g.variable(Shape::Scalar).unwrap();
        let x = match op {
            Input => a,
            Constant => g.literal(2.).unwrap(),
            Add | Sub | Mul | Scale => g.binary(op, a, a).unwrap(),
            Neg | Square | Reciprocal | Sqrt | Exp | Log | Sigmoid | Softplus | Sum => {
                g.unary(op, a).unwrap()
            }
            Broadcast => g.broadcast(a, 2).unwrap(),
            DividePacked | FmaPacked | Softmax | LogSumExp | Gather | Scatter | MatVec => {
                let n = if op == FmaPacked { 3 } else { 2 };
                let v = g.variable(Shape::Vector(n)).unwrap();
                match op {
                    Gather => g.gather(v, &[1, 0, 1]).unwrap(),
                    Scatter => g.scatter(v, 2, &[1, 1]).unwrap(),
                    MatVec => g.matvec(v, 2, &[1., 2., 3., 4.]).unwrap(),
                    _ => g.unary(op, v).unwrap(),
                }
            }
        };
        let y = if g.shape(x).unwrap() == Shape::Scalar {
            x
        } else {
            g.sum(x).unwrap()
        };
        let configs = [
            CompileOptions::default(),
            CompileOptions::bulk(Policy::Fast),
            CompileOptions::bulk(Policy::Checked),
            CompileOptions::bulk(Policy::IntegerChecked),
            CompileOptions::bulk(Policy::Certified),
        ];
        for opts in configs {
            let p = g.compile_with(y, opts);
            assert_eq!(p.is_ok(), op.supported(opts), "{op:?} {opts:?}: {p:?}");
            if let Ok(p) = p {
                if opts.policy == Policy::Certified {
                    assert!(matches!(p.workspace(), Err(Error::VerifierRequired)));
                    continue;
                }
                let input = vec![2.; p.input_len()];
                let mut ws = p.workspace().unwrap();
                let r = ws.hvp(&input, &vec![1.; p.active_len()]).unwrap();
                assert!(r.value.is_finite(), "{op:?} {opts:?}");
                assert_eq!(r.gradient.len(), p.active_len());
                assert_eq!(r.product.len(), p.active_len());
                assert!(r.gradient.iter().chain(&r.product).all(|x| x.is_finite()));
            }
        }
    }
}

/// Independent small dense forward Hessian oracle, not the native reverse
/// scheduler or its wire descriptor interpreter.
#[derive(Clone, Copy)]
struct Jet {
    v: f64,
    g: [f64; 2],
    h: [[f64; 2]; 2],
}
impl Jet {
    fn new(v: f64, g: [f64; 2]) -> Self {
        Self {
            v,
            g,
            h: [[0.; 2]; 2],
        }
    }
    fn scale(self, a: f64) -> Self {
        Self {
            v: self.v * a,
            g: self.g.map(|x| x * a),
            h: self.h.map(|r| r.map(|x| x * a)),
        }
    }
    fn add(self, b: Self) -> Self {
        Self {
            v: self.v + b.v,
            g: std::array::from_fn(|i| self.g[i] + b.g[i]),
            h: std::array::from_fn(|i| std::array::from_fn(|j| self.h[i][j] + b.h[i][j])),
        }
    }
    fn mul(self, b: Self) -> Self {
        Self {
            v: self.v * b.v,
            g: std::array::from_fn(|i| self.g[i] * b.v + self.v * b.g[i]),
            h: std::array::from_fn(|i| {
                std::array::from_fn(|j| {
                    self.h[i][j] * b.v
                        + self.g[i] * b.g[j]
                        + self.g[j] * b.g[i]
                        + self.v * b.h[i][j]
                })
            }),
        }
    }
}
#[test]
fn generated_scalar_dags_match_dense_hessian_oracle() {
    let mut state = 0x3e4f_7429_0244_b678_u64;
    let mut next = |n: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((state >> 32) as usize) % n
    };
    for _ in 0..128 {
        let mut g = Graph::new();
        let x = g.variable(Shape::Scalar).unwrap();
        let a = g.literal(0.5).unwrap();
        let d = g.data(Shape::Scalar).unwrap();
        let y = g.variable(Shape::Scalar).unwrap();
        let mut nodes = vec![x, a, d, y];
        let mut jets = vec![
            Jet::new(1.25, [1., 0.]),
            Jet::new(0.5, [0., 0.]),
            Jet::new(-0.5, [0., 0.]),
            Jet::new(-0.75, [0., 1.]),
        ];
        for _ in 0..8 {
            let i = next(nodes.len());
            let j = next(nodes.len());
            let a = nodes[i];
            let b = nodes[j];
            let ja = jets[i];
            let jb = jets[j];
            let (node, jet) = match next(5) {
                0 => (g.add(a, b).unwrap(), ja.add(jb)),
                1 => (g.sub(a, b).unwrap(), ja.add(jb.scale(-1.))),
                2 => (g.mul(a, b).unwrap(), ja.mul(jb)),
                3 => (g.square(a).unwrap(), ja.mul(ja)),
                _ => (g.neg(a).unwrap(), ja.scale(-1.)),
            };
            nodes.push(node);
            jets.push(jet);
        }
        let out = next(nodes.len());
        let expect = jets[out];
        let inputs = [1.25, -0.5, -0.75];
        let direction = [0.5, -1.5];
        let expected_h = expect.h.map(|r| r[0] * direction[0] + r[1] * direction[1]);
        for opts in [
            CompileOptions::default(),
            CompileOptions::bulk(Policy::Fast),
            CompileOptions::bulk(Policy::Checked),
            CompileOptions::bulk(Policy::IntegerChecked),
        ] {
            let p = g.compile_with(nodes[out], opts).unwrap();
            let mut w = p.workspace().unwrap();
            let r = w.hvp(&inputs, &direction).unwrap();
            near(r.value, expect.v);
            close(&r.gradient, &expect.g);
            close(&r.product, &expected_h);
            close(w.jacobian(&inputs).unwrap().as_slice(), &expect.g);
            let dense: Vec<f64> = expect.h.into_iter().flatten().collect();
            close(w.hessian(&inputs).unwrap().as_slice(), &dense);
            if p.supports(Method::Jvp) {
                close(
                    &w.jvp(&inputs, &direction).unwrap().tangent,
                    &[expect.g[0] * direction[0] + expect.g[1] * direction[1]],
                );
                close(
                    &w.vjp(&inputs, &[2.]).unwrap().gradient,
                    &expect.g.map(|v| 2. * v),
                );
            }
        }
    }
}
