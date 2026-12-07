//! Offline checker inputs from the real V2/V3 execution paths. Decimal u64
//! fields are exact binary64 bit patterns, not rounded decimal values.
use axiomad_v2::structured::{GradientWorkspace, Kernel, Policy, Prepared as V3, Workspace};
use axiomad_v2::Prepared as V2;

fn main() {
    println!("path,op,x,dx,seed,dseed,value,jvp,gradient,hvp");
    let ops = ["neg", "square", "exp", "log", "inv", "softplus", "sigmoid"];
    for op in ops {
        let wire2 = format!("AXIOMAD 2\ninputs 0 1 1\nmat 0 1 1 p:0\nunary 0 {op}\noutput 0");
        let wire3 = wire2.replacen("AXIOMAD 2", "AXIOMAD 3", 1);
        let v2 = V2::prepare(&wire2, &[]).unwrap();
        let v3 = V3::prepare(&wire3, &[], Policy::Ordered).unwrap();
        let mut ws = Workspace::default();
        let mut gw = GradientWorkspace::default();
        for x in [-40.0_f64, -8., -1.5, -0.125, -0., 0.125, 1., 1.5, 8., 40.] {
            if (op == "log" && x <= 0.) || (op == "inv" && x == 0.) {
                assert!(v2
                    .run(&[x], &[1.], &[0.75], &[1.], &[0.], &[0.])
                    .is_err());
                assert!(v3
                    .run_with_workspace(&mut ws, Kernel::Scalar, &[x], &[1.], &[0.75], &[1.], &[0.], &[0.])
                    .is_err());
                assert!(v3.gradient_with_workspace(&mut gw, &[x], &[1.]).is_err());
                continue;
            }
            // Nonzero direction, reverse seed, and seed derivative; reuse
            // V3 workspaces across values and failed evaluations.
            let (dx, w, dw) = (0.75_f64, -1.25_f64, 0.375_f64);
            let a = v2
                .run(&[x], &[1.], &[dx], &[w], &[0.], &[dw])
                .unwrap();
            let b = v3
                .run_with_workspace(&mut ws, Kernel::Scalar, &[x], &[1.], &[dx], &[w], &[0.], &[dw])
                .unwrap();
            for (path, out) in [("v2", &a), ("v3", b)] {
                println!(
                    "{path},{op},{},{},{},{},{},{},{},{}",
                    x.to_bits(),
                    dx.to_bits(),
                    w.to_bits(),
                    dw.to_bits(),
                    out.value[0].to_bits(),
                    out.jvp[0].to_bits(),
                    out.gradient[0].to_bits(),
                    out.hvp[0].to_bits()
                );
            }
            let (value, g) = v3.gradient_with_workspace(&mut gw, &[x], &[1.]).unwrap();
            println!(
                "gradient,{op},{},0,{},0,{},0,{},0",
                x.to_bits(),
                1.0_f64.to_bits(),
                value.to_bits(),
                g[0].to_bits()
            );
        }
        for x in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert!(v2.run(&[x], &[1.], &[0.], &[1.], &[0.], &[0.]).is_err());
            assert!(v3
                .run_with_workspace(&mut ws, Kernel::Scalar, &[x], &[1.], &[0.], &[1.], &[0.], &[0.])
                .is_err());
            assert!(v3.gradient_with_workspace(&mut gw, &[x], &[1.]).is_err());
        }
        // Unlike the HVP path, the first-order path need not evaluate log's
        // overflowing curvature. These are native boundary tests, not rows
        // of the four-component certificate trace.
        if op == "log" {
            let x = 1e-200_f64;
            let (v, g) = v3.gradient_with_workspace(&mut gw, &[x], &[1.]).unwrap();
            assert!(v.is_finite() && g[0].is_finite());
            assert!(v2.run(&[x], &[1.], &[1.], &[1.], &[0.], &[0.]).is_err());
            assert!(v3
                .run_with_workspace(&mut ws, Kernel::Scalar, &[x], &[1.], &[1.], &[1.], &[0.], &[0.])
                .is_err());
        }
    }
}
