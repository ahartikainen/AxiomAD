//! Independently evaluated output prefixes, NOT an instrumented internal
//! execution trace. The Lean fixture manually maps these three wire prefixes
//! to slots x, x*x, and x*x+x. General V3 lowering remains unverified.
use axiomad_v2::structured::{Kernel, Policy, Prepared, Workspace};

fn main() {
    let prefixes = [
        "AXIOMAD 3\ninputs 0 1 1\nmat 0 1 1 p:0\noutput 0",
        "AXIOMAD 3\ninputs 0 1 1\nmat 0 1 1 p:0\nunary 0 square\noutput 0",
        "AXIOMAD 3\ninputs 0 1 1\nmat 0 1 1 p:0\nunary 0 square\nadd 0 1\noutput 0",
    ];
    println!("sample,slot,x,dx,seed,dseed,value,jvp,gradient,hvp");
    for (sample, (x, dx, u, du)) in [
        (2.0_f64, 0.5_f64, 1.0_f64, 0.25_f64),
        (-1.5, 0.75, -1.25, 0.375),
        (0.125, -0.5, 2.0, -0.25),
    ]
    .into_iter()
    .enumerate()
    {
        let mut ws = Workspace::default();
        for (slot, wire) in prefixes.iter().enumerate() {
            let p = Prepared::prepare(wire, &[], Policy::Ordered).unwrap();
            let out = p
                .run_with_workspace(&mut ws, Kernel::Scalar, &[x], &[1.0], &[dx], &[u], &[0.0], &[du])
                .unwrap();
            println!(
                "{sample},{slot},{},{},{},{},{},{},{},{}",
                x.to_bits(), dx.to_bits(), u.to_bits(), du.to_bits(),
                out.value[0].to_bits(), out.jvp[0].to_bits(),
                out.gradient[0].to_bits(), out.hvp[0].to_bits(),
            );
        }
    }
}
