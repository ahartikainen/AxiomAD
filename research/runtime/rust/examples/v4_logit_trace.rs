//! Trace the actual SIMD value/gradient/HVP on identical predictors. Each
//! packet holds one repeated logit; varying labels and range boundaries are
//! tested separately. The independent Decimal checker uses exact bit inputs.
use axiomad_v2::v4_bulk::{Family, Input, LogitKernel, Op, Plan, Shape, SimdBackend};
fn main() {
    let blocked = std::env::var("AXIOMAD_BLOCKED_LOGIT").as_deref() == Ok("1");
    let layout = if blocked { "blocked" } else { "row-major" };
    println!("backend,rows,eta_bits,y,value_bits,gradient_bits,hvp_bits,layout");
    for backend in [SimdBackend::Avx2, SimdBackend::Avx512]
        .into_iter()
        .filter(|b| b.available())
    {
        let rows = if !blocked && backend == SimdBackend::Avx2 {
            4
        } else {
            8
        };
        let matrix = vec![1.; rows];
        for yi in [0., 1.] {
            let y = vec![yi; rows];
            let p = Plan::prepare(
                &[Input {
                    shape: Shape::Vector(1),
                    active: true,
                }],
                &[Op::Glm {
                    family: Family::BernoulliLogit,
                    input: 0,
                    log_scale: None,
                    rows,
                    matrix: &matrix,
                    y: &y,
                }],
                1,
                true,
            )
            .unwrap();
            let p = if blocked { p.with_blocked_logit() } else { p };
            let mut w = p
                .mixed_workspace_with_logit_kernel(backend, LogitKernel::ExperimentalPolynomial)
                .unwrap();
            let mut points = (-256..=256).map(|i| i as f64 * 2.).collect::<Vec<_>>();
            points.extend([-0., 0., -f64::from_bits(1), f64::from_bits(1), -20., 20.]);
            for k in (0..739).step_by(7) {
                let x = (k as f64 + 0.5) * std::f64::consts::LN_2;
                for z in [x - 1e-12, x, x + 1e-12] {
                    points.extend([z, -z]);
                }
            }
            for eta in points {
                let (v, g, h) = w.hvp(&[eta], &[1.]).unwrap();
                println!(
                    "{backend:?},{rows},{:016x},{yi},{:016x},{:016x},{:016x},{layout}",
                    eta.to_bits(),
                    v.to_bits(),
                    g[0].to_bits(),
                    h[0].to_bits()
                );
            }
        }
    }
}
