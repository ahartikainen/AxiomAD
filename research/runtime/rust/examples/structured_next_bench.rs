//! Single-thread diagnostic benchmark: allocations, lane SIMD and block replay.
//! Counts allocator calls in this process only, and logical retained primal slots.
use axiomad_v2::structured::{Kernel, Policy, Prepared, Workspace};
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

struct Counted;
static CALLS: AtomicUsize = AtomicUsize::new(0);
unsafe impl GlobalAlloc for Counted {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        CALLS.fetch_add(1, Ordering::Relaxed);
        System.alloc(layout)
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        CALLS.fetch_add(1, Ordering::Relaxed);
        System.alloc_zeroed(layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, n: usize) -> *mut u8 {
        CALLS.fetch_add(1, Ordering::Relaxed);
        System.realloc(ptr, layout, n)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout);
    }
}
#[global_allocator]
static ALLOCATOR: Counted = Counted;

fn measure(mut f: impl FnMut(), n: usize) -> (f64, usize) {
    for _ in 0..5 {
        f();
    }
    let start = CALLS.load(Ordering::Relaxed);
    let mut samples = [0.; 7];
    for s in &mut samples {
        let t = Instant::now();
        for _ in 0..n {
            f();
        }
        *s = t.elapsed().as_secs_f64() * 1e6 / n as f64;
    }
    let allocations = CALLS.load(Ordering::Relaxed) - start;
    samples.sort_by(f64::total_cmp);
    (samples[3], allocations)
}
fn main() {
    let (m, n, outer, inner) = (16, 16, 4, 64);
    let mut c = Vec::new();
    for i in 0..m {
        for j in 0..n {
            c.push(if i == j {
                "p:0".into()
            } else {
                format!("l:{}:8", (i + j) % 7 + 1)
            });
        }
    }
    let text=format!("AXIOMAD 3\ninputs 0 1 {}\nbatchmat 0 {m} {n} {outer} {inner} {}\nunary 0 square\nsum 0\noutput 0",outer*n*inner,c.join(" "));
    let p = Prepared::prepare(&text, &[], Policy::Ordered).unwrap();
    let x = (0..outer * n * inner)
        .map(|i| (i % 11) as f64 / 8.)
        .collect::<Vec<_>>();
    let dx = vec![0.25; x.len()];
    let q = [2.];
    let d = [0.5];
    let s = [1.];
    let sd = [0.];
    let mut w = Workspace::default();
    let reference = p.run(&q, &x, &d, &s, &dx, &sd).unwrap();
    assert_eq!(
        *p.run_with_workspace(&mut w, Kernel::Scalar, &q, &x, &d, &s, &dx, &sd)
            .unwrap(),
        reference
    );
    let fresh = measure(
        || {
            black_box(p.run(&q, &x, &d, &s, &dx, &sd).unwrap());
        },
        100,
    );
    let scalar = measure(
        || {
            black_box(
                p.run_with_workspace(&mut w, Kernel::Scalar, &q, &x, &d, &s, &dx, &sd)
                    .unwrap(),
            );
        },
        100,
    );
    let auto = measure(
        || {
            black_box(
                p.run_with_workspace(&mut w, Kernel::Auto, &q, &x, &d, &s, &dx, &sd)
                    .unwrap(),
            );
        },
        100,
    );
    assert_eq!(scalar.1, 0);
    assert_eq!(auto.1, 0);
    println!("case,median_us,allocations_700_evals,avx2,peak_primal_slots,replayed_instructions");
    for (name, (us, calls)) in [
        ("fresh_auto", fresh),
        ("workspace_scalar", scalar),
        ("workspace_auto", auto),
    ] {
        println!("{name},{us:.3},{calls},{},,", Kernel::avx2_available());
    }
    let t = format!(
        "AXIOMAD 3\ninputs 0 0 64\n{}\noutput 0",
        vec!["unary 0 neg"; 300].join("\n")
    );
    let p = Prepared::prepare(&t, &[], Policy::Ordered).unwrap();
    let x = vec![1.; 64];
    let d = vec![2.; 64];
    let s = vec![3.; 64];
    let sd = vec![4.; 64];
    let full = p.run(&[], &x, &[], &s, &d, &sd).unwrap();
    let (replay, stats) = p
        .run_checkpointed(17, Kernel::Auto, &[], &x, &[], &s, &d, &sd)
        .unwrap();
    assert_eq!(replay, full);
    let full = measure(
        || {
            black_box(p.run(&[], &x, &[], &s, &d, &sd).unwrap());
        },
        100,
    );
    let replay = measure(
        || {
            black_box(
                p.run_checkpointed(17, Kernel::Auto, &[], &x, &[], &s, &d, &sd)
                    .unwrap(),
            );
        },
        100,
    );
    println!(
        "chain_full,{:.3},{},{},{},0",
        full.0,
        full.1,
        Kernel::avx2_available(),
        p.stats().vector_slots
    );
    println!(
        "chain_checkpoint17,{:.3},{},{},{},{}",
        replay.0,
        replay.1,
        Kernel::avx2_available(),
        stats.peak_primal_slots,
        stats.replayed_instructions
    );
}
