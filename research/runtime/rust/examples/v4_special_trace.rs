//! Independent-oracle trace for bounded special-function providers.
use axiomad_v2::v4_probability::Density;
use axiomad_v2::v4_special::{
    bessel_jet, bessel_k_jet, error_function, gamma, inverse_erfc, log_gamma, normal_jet,
    normal_quantile, point_density, polygamma_jet, Bessel, Cdf, ScalarJet, Tail,
};
fn row(kind: &str, a: f64, b: f64, x: f64, r: Result<ScalarJet, &'static str>) {
    match r {
        Ok(j) => println!(
            "{kind},{a:.17e},{b:.17e},{x:.17e},ok,{:.17e},{:.17e},{:.17e}",
            j.value, j.first, j.second
        ),
        Err(_) => println!("{kind},{a:.17e},{b:.17e},{x:.17e},rejected,,,"),
    }
}
fn main() {
    println!("kind,a,b,x,status,value,first,second");
    let shapes = [0.0625, 0.125, 0.5, 1., 2., 8., 16., 100., 1024., 4096.];
    for &a in &shapes {
        let d = Cdf::Gamma { shape: a };
        for x in [
            1e-100,
            1e-12,
            0.01,
            0.5,
            1.,
            a * 0.1,
            a,
            a + 1.,
            a * 2.,
            100.,
            1e4,
        ] {
            for (tail, logkind, kind) in [
                (Tail::Lower, "gamma_logp", "gamma_p"),
                (Tail::Upper, "gamma_logq", "gamma_q"),
            ] {
                row(logkind, a, 0., x, d.jet(x, tail, true));
                row(kind, a, 0., x, d.jet(x, tail, false));
            }
        }
        for p in [
            1e-12,
            1e-6,
            0.01,
            0.1,
            0.5,
            0.9,
            0.99,
            1. - 1e-6,
            1. - 1e-12,
        ] {
            row("gamma_quantile", a, 0., p, d.quantile(p));
        }
        for &b in &shapes {
            let d = Cdf::Beta { alpha: a, beta: b };
            for x in [
                1e-100,
                1e-12,
                0.001,
                0.1,
                0.5,
                0.9,
                a / (a + b),
                (a + 1.) / (a + b + 2.),
                1. - 1e-12,
            ] {
                for (tail, logkind, kind) in [
                    (Tail::Lower, "beta_logp", "beta_p"),
                    (Tail::Upper, "beta_logq", "beta_q"),
                ] {
                    row(logkind, a, b, x, d.jet(x, tail, true));
                    row(kind, a, b, x, d.jet(x, tail, false));
                }
            }
            for p in [
                1e-12,
                1e-6,
                0.01,
                0.1,
                0.5,
                0.9,
                0.99,
                1. - 1e-6,
                1. - 1e-12,
            ] {
                row("beta_quantile", a, b, p, d.quantile(p));
            }
        }
    }
    for x in [
        -40., -38., -20., -8., -2., -0.1, -1e-100, 0., 1e-100, 0.1, 2., 8., 20., 38., 40.,
    ] {
        for (tail, logkind, kind) in [
            (Tail::Lower, "normal_logp", "normal_p"),
            (Tail::Upper, "normal_logq", "normal_q"),
        ] {
            row(logkind, 0., 0., x, normal_jet(x, tail, true));
            row(kind, 0., 0., x, normal_jet(x, tail, false));
        }
        if x.abs() <= 28. {
            row("erf", 0., 0., x, error_function(x, false));
            row("erfc", 0., 0., x, error_function(x, true));
        }
    }
    for p in [
        1e-150,
        1e-100,
        1e-20,
        1e-12,
        1e-6,
        0.01,
        0.1,
        0.5,
        0.9,
        0.99,
        1. - 1e-12,
    ] {
        row("normal_quantile", 0., 0., p, normal_quantile(p));
        row("inverse_erfc", 0., 0., p, inverse_erfc(p));
        row("inverse_erfc", 0., 0., 2. - p, inverse_erfc(2. - p));
    }
    row("inverse_erfc", 0., 0., 1., inverse_erfc(1.));
    for x in [
        2f64.powi(-20),
        1e-4,
        0.1,
        0.5,
        1.,
        1.461_632_144_968_362_2,
        2.,
        15.999,
        16.,
        100.,
        170.,
        1024.,
        1e6,
    ] {
        row("gamma", 0., 0., x, gamma(x));
        row("lgamma", 0., 0., x, log_gamma(x));
        for n in 0..=4 {
            row("polygamma", n as f64, 0., x, polygamma_jet(n, x));
        }
    }
    for n in [0, 1, 2, 3, 8, 16, 32] {
        for x in [-8., -4., -1., -1e-6, 0., 1e-6, 1., 4., 8.] {
            row("bessel_j", n as f64, 0., x, bessel_jet(Bessel::First, n, x));
            row(
                "bessel_i",
                n as f64,
                0.,
                x,
                bessel_jet(Bessel::ModifiedFirst, n, x),
            );
        }
    }
    for n in [-8., -2.5, 0., 0.5, 1., 3.75, 8.] {
        for x in [0.5, 1., 2., 4., 8.] {
            row("bessel_k", n, 0., x, bessel_k_jet(n, x));
        }
    }
    // Emit three derivative rows of the point-density Hessian for each point.
    for a in [0.0625, 1., 16., 100., 1e4, 1e6] {
        for b in [0.0625, 1., 16., 100., 1e4, 1e6] {
            for (family, kind, mean) in [
                (Density::GammaShapeRate, "gamma_point", a / b),
                (Density::BetaShapes, "beta_point", a / (a + b)),
            ] {
                let xs = if family == Density::GammaShapeRate {
                    [mean * 0.9, mean, mean * 1.1]
                } else {
                    [mean * 0.9, mean, mean + (1. - mean) * 0.1]
                };
                for x in xs {
                    let e = point_density(family, a, b, x).unwrap();
                    for i in 0..3 {
                        row(
                            &format!("{kind}_{i}"),
                            a,
                            b,
                            x,
                            Ok(ScalarJet {
                                value: e.value,
                                first: e.gradient[i],
                                second: e.hessian[i][i],
                            }),
                        );
                    }
                    row(
                        &format!("{kind}_mixed"),
                        a,
                        b,
                        x,
                        Ok(ScalarJet {
                            value: e.hessian[0][1],
                            first: e.hessian[0][2],
                            second: e.hessian[1][2],
                        }),
                    );
                }
            }
        }
    }
}
