//! Offline bit traces from two composed structured graphs. The Lean reference
//! specifies their scalar expressions independently; this is not a wire proof.
use axiomad_v2::structured::{Kernel, Policy, Prepared, Workspace, GradientWorkspace};
use axiomad_v2::Output;

fn bits(xs: &[f64]) -> String {
    xs.iter().map(|x| x.to_bits().to_string()).collect::<Vec<_>>().join(";")
}

fn main() {
    let models = [
        ("lower", "AXIOMAD 3\ninputs 0 3 2\nmat 0 2 2 p:0 l:1:2 p:1 p:2\ngather 0 0 1 0\nscatter 0 2 1 0 1\ntrisolve 0 2 lower p:0 p:1 p:2\nunary 0 sigmoid\nadd 0 1\nmul 0 0\nsum 0\noutput 0", 1),
        ("upper", "AXIOMAD 3\ninputs 0 3 2\ntrisolve 0 2 upper p:0 p:1 p:2\nunary 0 softplus\ngather 0 1 0 1\noutput 0", 3),
    ];
    println!("model,path,sample,params,input,dparams,dinput,seed,dseed,value,jvp,gradient,hvp,input_gradient,input_hvp");
    for (model, wire, width) in models {
        let prepared = Prepared::prepare(wire, &[], Policy::Ordered).unwrap();
        let mut ws = Workspace::default();
        let mut gw = GradientWorkspace::default();
        for (sample, (q,x,dq,dx)) in [
            ([2.,0.5,4.],[1.,-0.5],[0.25,-0.5,0.125],[0.5,-0.75]),
            ([-2.,-0.75,1.5],[-1.,0.25],[-0.125,0.5,-0.25],[-0.5,0.125]),
            ([1.5,0.,-2.],[0.5,0.75],[0.25,0.125,-0.5],[0.,0.5]),
        ].into_iter().enumerate() {
            let w = &[-1.25,0.5,2.][..width];
            let dw = &[0.375,-0.125,0.25][..width];
            let emit = |path: &str, r: &Output| {
                println!("{model},{path},{sample},{},{},{},{},{},{},{},{},{},{},{},{}",
                    bits(&q),bits(&x),bits(&dq),bits(&dx),bits(w),bits(dw),bits(&r.value),
                    bits(&r.jvp),bits(&r.gradient),bits(&r.hvp),bits(&r.input_gradient),bits(&r.input_hvp));
            };
            // Fail and reuse the same workspace to test recovery from partial state.
            assert!(prepared.run_with_workspace(&mut ws, Kernel::Scalar, &[0.,q[1],q[2]], &x, &dq, w, &dx, dw).is_err());
            for (name,kernel) in [("scalar",Kernel::Scalar),("auto",Kernel::Auto)] {
                let r = prepared.run_with_workspace(&mut ws,kernel,&q,&x,&dq,w,&dx,dw).unwrap();
                emit(name,r);
            }
            for block in [1,3] {
                let (r,_) = prepared.run_checkpointed(block,Kernel::Scalar,&q,&x,&dq,w,&dx,dw).unwrap();
                emit(if block==1 {"checkpoint1"} else {"checkpoint3"},&r);
            }
            if width==1 {
                // The dedicated path has seed one and no tangent/HVP.
                let (v,g) = prepared.gradient_with_workspace(&mut gw,&q,&x).unwrap();
                let zero = [0.;3];
                println!("{model},gradient,{sample},{},{},{},{},{},{},{},{},{},{},{},{}",
                    bits(&q),bits(&x),bits(&zero),bits(&zero[..2]),bits(&[1.]),bits(&[0.]),bits(&[v]),
                    bits(&[0.]),bits(g),bits(&[]),bits(&[]),bits(&[]));
            }
        }
    }
}
