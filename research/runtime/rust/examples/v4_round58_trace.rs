//! Independent-oracle trace through the actual shaped V4 graph, including
//! every Hessian column and both live-range packing policies.
use axiomad_v2::v4_bulk::{Input, Op, Plan, Shape};
use axiomad_v2::v4_probability::Density;
use axiomad_v2::v4_special::{LambertBranch, SpecialFunction, Tail};

fn emit(kind: &str, params: [f64; 3], x: &[f64], function: Option<SpecialFunction>) {
    let shape = if x.len() == 1 {
        Shape::Scalar
    } else {
        Shape::Vector(x.len())
    };
    let input = [Input {
        shape,
        active: true,
    }];
    let ops = if let Some(function) = function {
        vec![Op::Special { input: 0, function }]
    } else {
        vec![Op::Softmax(0), Op::NegHalfSquaredNorm(1)]
    };
    let output = ops.len();
    let p = Plan::prepare(&input, &ops, output, true).unwrap();
    let q = Plan::prepare(&input, &ops, output, false).unwrap();
    let mut w = p.mixed_workspace();
    let mut other = q.mixed_workspace();
    let mut first = p.workspace();
    for i in 0..x.len() {
        let mut d = vec![0.; x.len()];
        d[i] = 1.;
        let result = w.hvp(x, &d);
        let prefix = format!(
            "{kind},{:.17e},{:.17e},{:.17e},{},{:.17e},{:.17e},{:.17e},{i}",
            params[0],
            params[1],
            params[2],
            x.len(),
            x[0],
            x.get(1).copied().unwrap_or(0.),
            x.get(2).copied().unwrap_or(0.)
        );
        match result {
            Ok((v, g, h)) => {
                let (v2, g2, h2) = other.hvp(x, &d).unwrap();
                assert_eq!((v, g, h), (v2, g2, h2));
                let (v3, g3) = first.gradient(x).unwrap();
                assert_eq!(v, v3);
                assert_eq!(g, g3);
                println!(
                    "{prefix},ok,{v:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e}",
                    g[0],
                    g.get(1).copied().unwrap_or(0.),
                    g.get(2).copied().unwrap_or(0.),
                    h[0],
                    h.get(1).copied().unwrap_or(0.),
                    h.get(2).copied().unwrap_or(0.)
                );
            }
            Err(_) => {
                assert!(other.hvp(x, &d).is_err());
                println!("{prefix},rejected,,,,,,,");
            }
        }
    }
}
fn main() {
    println!("kind,a,b,c,n,x0,x1,x2,column,status,value,g0,g1,g2,h0,h1,h2");
    for r in [
        -0.5, -0.125, -0.124999, -1e-8, -1e-16, 0., 1e-16, 1e-8, 0.125, 0.125001, 0.5,
    ] {
        emit("log1pmx", [0.; 3], &[r], Some(SpecialFunction::Log1pmx));
    }
    for x in [
        [0., 0., 0.],
        [1000., 999., -1000.],
        [-1000., -1000.1, -1000.2],
        [0., -40., -41.],
        [1e100, 1e100, -1e100],
        [-745., 0., -2.],
        [1., 2., 3.],
    ] {
        emit("lse", [0.; 3], &x, Some(SpecialFunction::LogSumExp));
        emit("softmax_norm", [0.; 3], &x, None);
    }
    for (x, y) in [
        (0., -1e-12),
        (1000., 999.999999),
        (1., -40.),
        (-1000., -1001.),
        (1e100, -1e100),
        (0., -745.),
        (1., 1.),
        (1., 2.),
    ] {
        emit(
            "log_diff",
            [0.; 3],
            &[x, y],
            Some(SpecialFunction::LogDiffExp),
        );
    }
    for t in [1e-12, 0.01, 0.5, 0.99, 1. - 1e-12] {
        for (a, b) in [
            (0., 0.),
            (1e-12, 0.),
            (0., 1e-12),
            (1000., -1000.),
            (-1000., 1000.),
            (2., -3.),
            (-3., 2.),
            (1e100, 1e100),
        ] {
            emit(
                "log_mix",
                [0.; 3],
                &[t, a, b],
                Some(SpecialFunction::LogMix),
            );
        }
    }
    for x in [
        -1. / std::f64::consts::E + 1.01e-8,
        -0.36,
        -0.1,
        -1e-8,
        -1e-20,
        -1e-100,
        0.,
        1e-100,
        1e-8,
        0.5,
        1.,
        10.,
        1e100,
    ] {
        emit(
            "w0",
            [0.; 3],
            &[x],
            Some(SpecialFunction::LambertW(LambertBranch::Principal)),
        );
        if x < 0. {
            emit(
                "wm1",
                [0.; 3],
                &[x],
                Some(SpecialFunction::LambertW(LambertBranch::Lower)),
            );
        }
    }
    for a in [0., 0.5, 2., 4.] {
        for b in [0.5, 4.] {
            for c in [0.5, 2., 8.] {
                for z in [-0.5, 0., 0.5, 0.75] {
                    emit(
                        "2f1",
                        [a, b, c],
                        &[z],
                        Some(SpecialFunction::Hypergeometric2F1 { a, b, c }),
                    );
                }
            }
        }
    }
    for h in [-8., -2., 0., 0.1, 2., 8.] {
        for a in [-4., -0.1, 0., 0.5, 4.] {
            emit("owen", [0.; 3], &[h, a], Some(SpecialFunction::OwensT));
        }
    }
    for (a, b, x) in [
        (0.5, 0.5, 0.0002),
        (0.5, 1., 8.),
        (8., 8., 1.),
        (1., 1., 1.),
        (1., 2., 0.2),
        (2.3, 3.7, 0.3),
        (8., 0.5, 0.5),
        (0.5, 8., 0.5),
        (3., 2., 0.9),
        (1., 1., 0.9999),
        (8., 8., 0.0001),
        (8., 0.5, 0.9999),
    ] {
        for (name, family) in [
            ("gamma", Density::GammaShapeRate),
            ("beta", Density::BetaShapes),
        ] {
            if name == "beta" && x >= 1. {
                continue;
            }
            if name == "gamma" && !(1e-4..=8.).contains(&(b * x)) {
                continue;
            }
            for (suffix, tail) in [("p", Tail::Lower), ("q", Tail::Upper)] {
                for logarithmic in [false, true] {
                    let kind = format!("{name}_{}{suffix}", if logarithmic { "log" } else { "" });
                    emit(
                        &kind,
                        [0.; 3],
                        &[a, b, x],
                        Some(SpecialFunction::ActiveCdf {
                            family,
                            tail,
                            logarithmic,
                        }),
                    );
                }
            }
        }
    }
}
