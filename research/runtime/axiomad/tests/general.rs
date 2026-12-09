use axiomad::{CompileOptions, Error, ExecutionPolicy as Policy, Graph, Method, Shape};

fn configs() -> Vec<CompileOptions> {
    let mut all = vec![CompileOptions::default()];
    for policy in [Policy::Fast, Policy::Checked, Policy::IntegerChecked] {
        for reuse_arena in [false, true] {
            all.push(CompileOptions {
                reuse_arena,
                ..CompileOptions::bulk(policy)
            });
        }
    }
    all
}
fn close(got: &[f64], expected: &[f64]) {
    assert_eq!(got.len(), expected.len());
    for (&a, &b) in got.iter().zip(expected) {
        assert!((a - b).abs() <= 2e-12 * (1. + b.abs()), "{a} != {b}");
    }
}

#[test]
fn vector_output_uses_full_seed_and_active_coordinates() {
    // f_i = s * (x_i + c_i)^2. Runtime order x, inactive c, s, dead.
    let mut g = Graph::new();
    let x = g.variable(Shape::Vector(3)).unwrap();
    let c = g.data(Shape::Vector(3)).unwrap();
    let a = g.add(x, c).unwrap();
    let q = g.mul(a, a).unwrap();
    let s = g.variable(Shape::Scalar).unwrap();
    let z = g.scale(s, q).unwrap();
    let dead = g.variable(Shape::Scalar).unwrap();
    g.mul(dead, dead).unwrap();
    let input = [1., 5., -1., 1., -2., 3., 2., 7.];
    let dir = [1., -2., 3., 4., 9.];
    let seed = [2., -1., 3.];
    let jacobian = [8., 0., 0., 4., 0., 0., 12., 0., 9., 0., 0., 0., 8., 4., 0.];
    for options in configs() {
        let p = g.compile_with(z, options).unwrap();
        assert_eq!(p.output_shape(), Shape::Vector(3));
        assert_eq!(p.active_len(), 5);
        assert_eq!(p.input_len(), 8);
        assert!(p.supports(Method::Jacobian));
        assert!(!p.supports(Method::Hessian));
        let mut w = p.workspace().unwrap();
        // Alternate methods and invalid requests on the same buffers.
        for _ in 0..3 {
            close(&w.value(&input).unwrap(), &[8., 18., 8.]);
            let j = w.jvp(&input, &dir).unwrap();
            close(&j.value, &[8., 18., 8.]);
            close(&j.tangent, &[24., 12., 40.]);
            let v = w.vjp(&input, &seed).unwrap();
            close(&v.value, &j.value);
            close(&v.gradient, &[16., -12., 24., 11., 0.]);
            let m = w.jacobian(&input).unwrap();
            assert_eq!(m.shape(), (3, 5));
            close(m.as_slice(), &jacobian);
            close(m.row(1).unwrap(), &[0., 12., 0., 9., 0.]);
            assert_eq!(m.get(3, 0), None);
            assert_eq!(m.get(0, 5), None);
            assert!(w.vjp(&input, &[1., 2.]).is_err());
            assert!(w.vjp(&input, &[0., f64::NAN, 1.]).is_err());
            assert!(w.jvp(&input, &[1.; 4]).is_err());
            assert_eq!(
                w.hessian(&input),
                Err(Error::UnsupportedMethod(Method::Hessian))
            );
            assert_eq!(
                w.grad(&input),
                Err(Error::UnsupportedMethod(Method::Gradient))
            );
            close(&w.vjp(&input, &[0.; 3]).unwrap().gradient, &[0.; 5]);
        }
    }
    assert!(g
        .compile_with(z, CompileOptions::bulk(Policy::Certified))
        .is_err());
}

#[test]
fn jacobian_forward_columns_and_scalar_hessian() {
    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar).unwrap();
    let c = g.constant(Shape::Vector(4), &[1., 2., -3., 4.]).unwrap();
    let v = g.scale(x, c).unwrap();
    let q = g.mul(v, v).unwrap();
    let z = g.sum(q).unwrap();
    for options in configs() {
        let p = g.compile_with(q, options).unwrap();
        let m = p.workspace().unwrap().jacobian(&[2.]).unwrap();
        assert_eq!(m.shape(), (4, 1));
        close(m.as_slice(), &[4., 16., 36., 64.]);
        let p = g.compile_with(z, options).unwrap();
        let mut w = p.workspace().unwrap();
        let h = w.hessian(&[2.]).unwrap();
        assert_eq!(h.shape(), (1, 1));
        close(h.as_slice(), &[60.]);
        close(w.jacobian(&[2.]).unwrap().as_slice(), &[120.]);
    }

    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar).unwrap();
    let data = g.data(Shape::Scalar).unwrap();
    let y = g.variable(Shape::Scalar).unwrap();
    let xx = g.mul(x, x).unwrap();
    let xy = g.mul(x, y).unwrap();
    let t = g.mul(data, xx).unwrap();
    let z = g.add(t, xy).unwrap();
    let yy = g.mul(y, y).unwrap();
    let z = g.add(z, yy).unwrap();
    for options in configs() {
        let p = g.compile_with(z, options).unwrap();
        let mut w = p.workspace().unwrap();
        let h = w.hessian(&[2., 3., 4.]).unwrap();
        assert_eq!(h.shape(), (2, 2));
        close(h.as_slice(), &[6., 1., 1., 2.]);
        close(w.jacobian(&[2., 3., 4.]).unwrap().as_slice(), &[16., 10.]);
        close(
            &w.hvp(&[2., 3., 4.], &[2., -3.]).unwrap().product,
            &[9., -4.],
        );
    }
}

#[test]
fn direct_input_output_and_inactive_literal_vectors() {
    let mut g = Graph::new();
    let x = g.variable(Shape::Vector(3)).unwrap();
    let fixed = g.constant(Shape::Vector(3), &[-0., 2., 4.]).unwrap();
    // Output must survive the later forward instruction and arena reuse.
    g.mul(x, x).unwrap();
    for options in configs() {
        let p = g.compile_with(x, options).unwrap();
        let mut w = p.workspace().unwrap();
        let x = [-0., 2., 4.];
        let val = w.value(&x).unwrap();
        assert_eq!(val[0].to_bits(), (-0.0_f64).to_bits());
        close(&w.jvp(&x, &[4., 5., 6.]).unwrap().tangent, &[4., 5., 6.]);
        close(&w.vjp(&x, &[7., 8., 9.]).unwrap().gradient, &[7., 8., 9.]);
        let m = w.jacobian(&x).unwrap();
        close(m.as_slice(), &[1., 0., 0., 0., 1., 0., 0., 0., 1.]);
        let p = g.compile_with(fixed, options).unwrap();
        let mut w = p.workspace().unwrap();
        close(&w.jvp(&x, &[1.; 3]).unwrap().tangent, &[0.; 3]);
        close(&w.vjp(&x, &[1.; 3]).unwrap().gradient, &[0.; 3]);
        close(w.jacobian(&x).unwrap().as_slice(), &[0.; 9]);
    }
}

#[test]
fn width_one_vector_is_not_scalar_and_empty_active_axis() {
    let mut g = Graph::new();
    let x = g.data(Shape::Vector(1)).unwrap();
    let y = g.sum(x).unwrap();
    for options in configs() {
        let p = g.compile_with(x, options).unwrap();
        let mut w = p.workspace().unwrap();
        assert_eq!(w.value(&[4.]).unwrap(), [4.]);
        assert_eq!(w.jvp(&[4.], &[]).unwrap().tangent, [0.]);
        assert!(w.vjp(&[4.], &[2.]).unwrap().gradient.is_empty());
        assert_eq!(w.jacobian(&[4.]).unwrap().shape(), (1, 0));
        assert!(w.hessian(&[4.]).is_err());
        let p = g.compile_with(y, options).unwrap();
        let mut w = p.workspace().unwrap();
        assert_eq!(w.hessian(&[4.]).unwrap().shape(), (0, 0));
        assert!(w.hessian(&[f64::INFINITY]).is_err());
    }
}

#[test]
fn primal_domain_is_wider_than_derivative_domain() {
    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar).unwrap();
    let y = g.sqrt(x).unwrap();
    for options in configs().into_iter().skip(1) {
        let p = g.compile_with(y, options).unwrap();
        let mut w = p.workspace().unwrap();
        assert_eq!(w.value(&[0.]).unwrap(), [0.]);
        assert!(w.jvp(&[0.], &[1.]).is_err());
        assert!(w.grad(&[0.]).is_err());
        assert!(w.vjp(&[0.], &[1.]).is_err());
        assert!(w.value(&[-1.]).is_err());
        close(&w.jvp(&[4.], &[2.]).unwrap().tangent, &[0.5]);
        close(&w.vjp(&[4.], &[2.]).unwrap().gradient, &[0.5]);
        close(&w.value(&[9.]).unwrap(), &[3.]);
    }
    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar).unwrap();
    let y = g.log(x).unwrap();
    let p = g.compile(y).unwrap();
    let mut w = p.workspace().unwrap();
    let tiny = f64::from_bits(1);
    close(&w.value(&[tiny]).unwrap(), &[tiny.ln()]);
    assert!(w.jvp(&[tiny], &[1.]).is_err());
    close(&w.value(&[2.]).unwrap(), &[2.0_f64.ln()]);
}

#[test]
fn dead_invalid_primal_is_not_silently_removed() {
    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar).unwrap();
    let y = g.variable(Shape::Vector(2)).unwrap();
    g.reciprocal(x).unwrap();
    for options in configs() {
        let p = g.compile_with(y, options).unwrap();
        let mut w = p.workspace().unwrap();
        assert!(w.value(&[0., 1., 2.]).is_err());
        assert!(w.jvp(&[0., 1., 2.], &[1.; 3]).is_err());
        assert!(w.vjp(&[0., 1., 2.], &[1.; 2]).is_err());
        close(&w.value(&[2., 1., 2.]).unwrap(), &[1., 2.]);
    }
}

#[test]
fn fast_bulk_softmax_vector_output() {
    let mut g = Graph::new();
    let x = g.variable(Shape::Vector(3)).unwrap();
    let y = g.softmax(x).unwrap();
    for reuse_arena in [false, true] {
        let p = g
            .compile_with(
                y,
                CompileOptions {
                    reuse_arena,
                    ..CompileOptions::bulk(Policy::Fast)
                },
            )
            .unwrap();
        let mut w = p.workspace().unwrap();
        let x = [-0.5_f64, 1., 2.];
        let norm: f64 = x.iter().map(|x| x.exp()).sum();
        let probs = x.map(|x| x.exp() / norm);
        let expected: Vec<f64> = (0..3)
            .flat_map(|i| (0..3).map(move |j| probs[i] * (f64::from(i == j) - probs[j])))
            .collect();
        close(&w.value(&x).unwrap(), &probs);
        close(w.jacobian(&x).unwrap().as_slice(), &expected);
        let direction = [1., -2., 3.];
        let seed = [-1., 2., 0.5];
        let j = w.jvp(&x, &direction).unwrap();
        let v = w.vjp(&x, &seed).unwrap();
        let l: f64 = j.tangent.iter().zip(seed).map(|(a, b)| a * b).sum();
        let r: f64 = v.gradient.iter().zip(direction).map(|(a, b)| a * b).sum();
        close(&[l], &[r]);
    }
}

#[test]
fn public_dense_limits_reject_without_evaluating() {
    let mut g = Graph::new();
    let x = g.variable(Shape::Vector(1001)).unwrap();
    let sum = g.sum(x).unwrap();
    for out in [x, sum] {
        let p = g.compile(out).unwrap();
        let mut w = p.workspace().unwrap();
        let result = if out == x {
            w.jacobian(&vec![1.; 1001])
        } else {
            w.hessian(&vec![1.; 1001])
        };
        assert_eq!(
            result,
            Err(Error::ResourceLimit("dense derivative entries"))
        );
    }
}

#[test]
fn generated_vector_graphs_match_independent_dense_oracle() {
    // Independent forward first-order jets; no calls to the native AD engines.
    #[derive(Clone, Copy)]
    struct Jet {
        value: f64,
        grad: [f64; 5],
    }
    impl Jet {
        fn add(self, b: Self) -> Self {
            Self {
                value: self.value + b.value,
                grad: std::array::from_fn(|i| self.grad[i] + b.grad[i]),
            }
        }
        fn sub(self, b: Self) -> Self {
            Self {
                value: self.value - b.value,
                grad: std::array::from_fn(|i| self.grad[i] - b.grad[i]),
            }
        }
        fn mul(self, b: Self) -> Self {
            Self {
                value: self.value * b.value,
                grad: std::array::from_fn(|i| self.value * b.grad[i] + b.value * self.grad[i]),
            }
        }
    }
    let mut rng = 0xbaad_0422_39a8_0fa0_u64;
    let mut next = |n: usize| {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
        ((rng >> 32) as usize) % n
    };
    for _ in 0..128 {
        let mut g = Graph::new();
        let x = g.variable(Shape::Vector(4)).unwrap();
        let d = g.data(Shape::Vector(4)).unwrap();
        let a = g.variable(Shape::Scalar).unwrap();
        let xvals = [1., -1., 0.5, 0.];
        let dvals = [0.5, 1., -0.5, -1.];
        let ajet = Jet {
            value: 0.5,
            grad: [0., 0., 0., 0., 1.],
        };
        let xjets: [Jet; 4] = std::array::from_fn(|i| Jet {
            value: xvals[i],
            grad: std::array::from_fn(|j| f64::from(i == j)),
        });
        let djets = dvals.map(|value| Jet {
            value,
            grad: [0.; 5],
        });
        let mut vectors = vec![(x, xjets), (d, djets)];
        for _ in 0..7 {
            let (ni, vi) = vectors[next(vectors.len())];
            let (nj, vj) = vectors[next(vectors.len())];
            let (node, jets) = match next(4) {
                0 => (
                    g.add(ni, nj).unwrap(),
                    std::array::from_fn(|k| vi[k].add(vj[k])),
                ),
                1 => (
                    g.sub(ni, nj).unwrap(),
                    std::array::from_fn(|k| vi[k].sub(vj[k])),
                ),
                2 => (
                    g.mul(ni, nj).unwrap(),
                    std::array::from_fn(|k| vi[k].mul(vj[k])),
                ),
                _ => (g.scale(a, ni).unwrap(), vi.map(|v| ajet.mul(v))),
            };
            vectors.push((node, jets));
        }
        let (output, jets) = vectors[next(vectors.len())];
        let inputs = [xvals.as_slice(), dvals.as_slice(), &[ajet.value]].concat();
        let dir = [1., -0.5, 2., -1., 0.5];
        let seed = [0.5, 1., -1., 2.];
        let values = jets.map(|j| j.value);
        let tangents = jets.map(|j| j.grad.iter().zip(dir).map(|(a, b)| a * b).sum());
        let grads: [f64; 5] =
            std::array::from_fn(|i| jets.iter().zip(seed).map(|(j, w)| j.grad[i] * w).sum());
        let matrix: Vec<f64> = jets.iter().flat_map(|j| j.grad).collect();
        for options in configs() {
            let p = g.compile_with(output, options).unwrap();
            let mut w = p.workspace().unwrap();
            close(&w.value(&inputs).unwrap(), &values);
            let j = w.jvp(&inputs, &dir).unwrap();
            close(&j.value, &values);
            close(&j.tangent, &tangents);
            let v = w.vjp(&inputs, &seed).unwrap();
            close(&v.value, &values);
            close(&v.gradient, &grads);
            close(w.jacobian(&inputs).unwrap().as_slice(), &matrix);
        }
    }
}

#[test]
fn legacy_native_scalar_entry_points_keep_their_shape_contract() {
    use axiomad_v2::v4_bulk::{Input, Plan};
    let inputs = [Input {
        shape: Shape::Vector(1),
        active: true,
    }];
    assert!(Plan::prepare(&inputs, &[], 0, true).is_err());
    let p = Plan::prepare_general(&inputs, &[], 0, true).unwrap();
    assert_eq!(p.output_shape(), Shape::Vector(1));
    assert_eq!(p.output_len(), 1);
    assert!(p.workspace().gradient(&[2.]).is_err());
    assert!(p.mixed_workspace().hvp(&[2.], &[1.]).is_err());
    assert!(p.checked_workspace().unwrap().gradient(&[2.]).is_err());
    assert!(p
        .integer_checked_workspace()
        .unwrap()
        .hvp(&[2.], &[1.])
        .is_err());
    let mut w = p.workspace();
    assert!(w.vjp(&[2.], &[]).is_err());
    assert!(w.vjp(&[2.], &[f64::INFINITY]).is_err());
    let (value, gradient) = w.vjp(&[2.], &[3.]).unwrap();
    assert_eq!(value, &[2.]);
    assert_eq!(gradient, &[3.]);
}

#[test]
fn native_forward_buffers_are_reused() {
    use axiomad_v2::{structured as v3, v4_bulk as v4};
    let p = v3::Prepared::prepare(
        "AXIOMAD 3\ninputs 0 0 2\nunary 0 square\noutput 0",
        &[],
        v3::Policy::Ordered,
    )
    .unwrap();
    let mut primal = v3::GradientWorkspace::default();
    let ptr = p
        .value_with_workspace(&mut primal, &[], &[2., 3.])
        .unwrap()
        .as_ptr();
    let bytes = primal.allocated_buffer_bytes();
    assert_eq!(
        p.value_with_workspace(&mut primal, &[], &[4., 5.])
            .unwrap()
            .as_ptr(),
        ptr
    );
    assert_eq!(primal.allocated_buffer_bytes(), bytes);
    let mut dual = v3::Workspace::default();
    let ptr = p
        .value_and_jvp_with_workspace(&mut dual, &[], &[2., 3.], &[], &[1., 2.])
        .unwrap()
        .1
        .as_ptr();
    let cap = dual.dual_capacity();
    assert_eq!(
        p.value_and_jvp_with_workspace(&mut dual, &[], &[4., 5.], &[], &[3., 4.])
            .unwrap()
            .1
            .as_ptr(),
        ptr
    );
    assert_eq!(dual.dual_capacity(), cap);

    let inputs = [v4::Input {
        shape: Shape::Vector(2),
        active: true,
    }];
    let p = v4::Plan::prepare_general(&inputs, &[v4::Op::Mul(0, 0)], 1, true).unwrap();
    let mut w = p.workspace();
    let ptr = w.value(&[2., 3.]).unwrap().as_ptr();
    let bytes = w.buffer_bytes();
    assert_eq!(w.value(&[4., 5.]).unwrap().as_ptr(), ptr);
    assert_eq!(w.buffer_bytes(), bytes);
    let mut w = p.mixed_workspace();
    let ptr = w.jvp(&[2., 3.], &[1., 2.]).unwrap().1.as_ptr();
    let bytes = w.buffer_bytes();
    assert_eq!(w.jvp(&[4., 5.], &[3., 4.]).unwrap().1.as_ptr(), ptr);
    assert_eq!(w.buffer_bytes(), bytes);
    let mut w = p.integer_checked_workspace().unwrap();
    let ptr = w.jvp(&[2., 3.], &[1., 2.]).unwrap().1.as_ptr();
    assert_eq!(w.jvp(&[4., 5.], &[3., 4.]).unwrap().1.as_ptr(), ptr);
}
