//! Machine-word round-trip trace for independent high-precision comparison.
use axiomad_v2::v4_probability::{
    gamma_jet, Coordinates, Density, PreparedDensity, MAX_PARAMETER, MIN_PARAMETER,
};

fn main() {
    println!("family,coordinates,observations,a,b,d0,d1,value,g0,g1,h0,h1,aa,ab,bb");
    let shapes = [
        MIN_PARAMETER,
        1e-5,
        0.001,
        0.1,
        0.5,
        1.,
        1.461_632_144_968_362_2,
        2.,
        15.999_999_999,
        16.,
        16.000_000_001,
        100.,
        1e4,
        MAX_PARAMETER,
    ];
    let mut random = 0x7d8f2394acb17913u64;
    let mut rand = || {
        random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
        (random >> 11) as f64 / (1u64 << 53) as f64
    };
    let mut pairs = Vec::new();
    for &a in &shapes {
        let j = gamma_jet(a).unwrap();
        println!(
            "jet,positive,,{a:.17e},0,0,0,{:.17e},{:.17e},0,0,0,{:.17e},0,0",
            j.log_gamma, j.digamma, j.trigamma
        );
        for &b in &shapes {
            pairs.push([a, b]);
        }
    }
    for _ in 0..256 {
        pairs.push([
            2f64.powf(-19.9 + 39.8 * rand()),
            2f64.powf(-19.9 + 39.8 * rand()),
        ]);
    }
    for family in [Density::GammaShapeRate, Density::BetaShapes] {
        let datasets: &[&[f64]] = match family {
            Density::GammaShapeRate => &[
                &[0.01, 0.2, 0.5, 1., 2., 3., 100.],
                &[1e-100, 1e-12, 0.125, 1., 1e12, 1e100],
            ],
            Density::BetaShapes => &[
                &[0.001, 0.02, 0.2, 0.5, 0.8, 0.95, 0.999],
                &[
                    1e-100,
                    1e-12,
                    0.125,
                    0.5,
                    0.875,
                    1. - 1e-12,
                    1. - f64::EPSILON / 2.,
                ],
            ],
        };
        let f = if family == Density::GammaShapeRate {
            "gamma"
        } else {
            "beta"
        };
        for y in datasets {
            let p = PreparedDensity::prepare(family, y).unwrap();
            let ys = y
                .iter()
                .map(|v| format!("{v:.17e}"))
                .collect::<Vec<_>>()
                .join(";");
            for &[a, b] in &pairs {
                for (coord, c) in [
                    ("positive", Coordinates::Positive),
                    ("log", Coordinates::Log),
                    ("log_jacobian", Coordinates::LogWithJacobian),
                ] {
                    let log_inside = |v: f64| {
                        let x = v.ln();
                        // Some libm implementations round exp(log(endpoint))
                        // outside the box. Keep the fixture size independent
                        // of that platform-specific endpoint rounding.
                        if x.exp() < MIN_PARAMETER {
                            x + 1e-14
                        } else if x.exp() > MAX_PARAMETER {
                            x - 1e-14
                        } else {
                            x
                        }
                    };
                    let x = if c == Coordinates::Positive {
                        [a, b]
                    } else {
                        [log_inside(a), log_inside(b)]
                    };
                    let e = p
                        .evaluate(x, c)
                        .unwrap_or_else(|e| panic!("{f} {coord} {x:?}: {e}"));
                    let d = [0.125, -0.75];
                    let h = e.hvp(d).unwrap();
                    println!("{f},{coord},{ys},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e}",x[0],x[1],d[0],d[1],e.value,e.gradient[0],e.gradient[1],h[0],h[1],e.curvature[0],e.curvature[1],e.curvature[2]);
                }
            }
        }
        // Hard near-mode cancellation cases, not only generic random points.
        for a in [0.1, 1., 16., 1e4, MAX_PARAMETER] {
            for b in [0.1, 1., 16., 1e4, MAX_PARAMETER] {
                let y = if family == Density::GammaShapeRate {
                    a / b
                } else {
                    a / (a + b)
                };
                let p = PreparedDensity::prepare(family, &[y]).unwrap();
                let e = p.evaluate([a, b], Coordinates::Positive).unwrap();
                let d = [0.125, -0.75];
                let h = e.hvp(d).unwrap();
                println!("{f},positive,{y:.17e},{a:.17e},{b:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e},{:.17e}",d[0],d[1],e.value,e.gradient[0],e.gradient[1],h[0],h[1],e.curvature[0],e.curvature[1],e.curvature[2]);
            }
        }
    }
}
