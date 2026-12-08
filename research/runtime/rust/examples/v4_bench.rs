//! Warm native V3/V4 comparison, with optional Linux BridgeStan 2.9 model.
//! Build the fixture v4_fixed_scale.stan with stanc 2.40 --O1, C++ -O2.
//! A scalar SSA graph is deliberately compared with the vectorized V3 graph
//! and compiled Stan; it is a baseline, not a claim that scalarization wins.
use axiomad_v2::{
    structured::{GradientWorkspace, Policy, Prepared},
    v4::{Input, Op, Plan, Ty, Value},
    v4_bulk as bulk,
};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
    fmt::Write,
    hint::black_box,
    time::Instant,
};

// Rust allocations only (not the C++ allocator or OS-level memory).
struct Counting;
thread_local! {
    static TRACK: Cell<bool> = const { Cell::new(false) };
    static CALLS: Cell<usize> = const { Cell::new(0) };
}
fn count() {
    let _ = TRACK.try_with(|t| {
        if t.get() {
            let _ = CALLS.try_with(|c| c.set(c.get() + 1));
        }
    });
}
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        count();
        unsafe { System.alloc(l) }
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        count();
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        count();
        unsafe { System.realloc(p, l, n) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static ALLOC: Counting = Counting;
const K: usize = 4;
const POINTS: usize = 64;
const REPEATS: usize = 9;
const ACTIVE: Input = Input {
    ty: Ty::Real,
    active: true,
};
fn literal(x: f64) -> Op {
    Op::Literal(Ty::Real, Value::Real(x))
}

fn graph(x: &[[f64; K]], y: &[f64]) -> (Vec<Op>, usize) {
    let mut ops = Vec::new();
    let mut emit = |op| {
        let r = K + ops.len();
        ops.push(op);
        r
    };
    let zero = emit(literal(0.));
    let weight = emit(literal(-0.5));
    let mut sum = zero;
    for (row, &yi) in x.iter().zip(y) {
        let mut r = zero;
        for (j, &xij) in row.iter().enumerate() {
            let c = emit(literal(xij));
            let prod = emit(Op::Mul(c, j));
            r = emit(Op::Add(r, prod));
        }
        let c = emit(literal(-yi));
        r = emit(Op::Add(r, c));
        let sq = emit(Op::Mul(r, r));
        sum = emit(Op::Add(sum, sq));
    }
    let output = emit(Op::Mul(sum, weight));
    (ops, output)
}
fn wire(x: &[[f64; K]], y: &[f64]) -> (String, Vec<f64>) {
    let n = x.len();
    let data = x
        .iter()
        .flatten()
        .copied()
        .chain(y.iter().map(|v| -v))
        .collect::<Vec<_>>();
    let mut s = format!("AXIOMAD 3\ninputs {} {K} 1\nmat 0 {K} 1", data.len());
    for j in 0..K {
        write!(s, " p:{j}").unwrap();
    }
    write!(s, "\nmat 0 {n} {K}").unwrap();
    for j in 0..n * K {
        write!(s, " d:{j}").unwrap();
    }
    write!(s, "\nmat 2 {n} 1").unwrap();
    for j in n * K..n * (K + 1) {
        write!(s, " d:{j}").unwrap();
    }
    s.push_str("\nadd 0 1\nunary 0 square\nsum 0\ndiag 0 1 l:-1:2\noutput 0\n");
    (s, data)
}
fn elapsed<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    let x = f();
    (x, t.elapsed().as_secs_f64() * 1e6)
}
fn median(xs: &mut [f64]) -> f64 {
    xs.sort_by(f64::total_cmp);
    xs[xs.len() / 2]
}
fn allocs(f: impl FnOnce()) -> usize {
    CALLS.with(|c| c.set(0));
    TRACK.with(|t| t.set(true));
    f();
    TRACK.with(|t| t.set(false));
    CALLS.with(Cell::get)
}
fn compare(a: f64, b: f64) -> f64 {
    let e = (a - b).abs();
    assert!(e <= 1e-8 + 1e-10 * b.abs(), "mismatch {a} {b}");
    e
}

#[cfg(target_os = "linux")]
mod stan {
    use super::*;
    use std::{
        ffi::{c_char, c_int, c_uint, c_void, CStr, CString},
        path::Path,
        ptr,
    };
    #[link(name = "dl")]
    extern "C" {
        fn dlopen(name: *const c_char, flags: c_int) -> *mut c_void;
        fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
        fn dlclose(handle: *mut c_void) -> c_int;
        fn dlerror() -> *const c_char;
    }
    type Construct = unsafe extern "C" fn(*const c_char, c_uint, *mut *mut c_char) -> *mut c_void;
    type Destroy = unsafe extern "C" fn(*mut c_void);
    type Info = unsafe extern "C" fn(*const c_void) -> *const c_char;
    type Count = unsafe extern "C" fn(*const c_void) -> c_int;
    type Gradient = unsafe extern "C" fn(
        *const c_void,
        bool,
        bool,
        *const f64,
        *mut f64,
        *mut f64,
        *mut *mut c_char,
    ) -> c_int;
    type Free = unsafe extern "C" fn(*mut c_char);
    struct Library(*mut c_void);
    impl Library {
        fn new(path: &Path) -> Self {
            use std::os::unix::ffi::OsStrExt;
            let path = CString::new(path.as_os_str().as_bytes()).unwrap();
            // Optional benchmark-only dynamic library loading. Exact BridgeStan
            // C ABI signatures below match its public header.
            let h = unsafe { dlopen(path.as_ptr(), 2) };
            if h.is_null() {
                let e = unsafe { dlerror() };
                panic!(
                    "dlopen failed: {}",
                    if e.is_null() {
                        "unknown".into()
                    } else {
                        unsafe { CStr::from_ptr(e) }.to_string_lossy()
                    }
                );
            }
            Self(h)
        }
        unsafe fn symbol<T: Copy>(&self, name: &str) -> T {
            let name = CString::new(name).unwrap();
            let s = unsafe { dlsym(self.0, name.as_ptr()) };
            assert!(!s.is_null(), "missing symbol {name:?}");
            assert_eq!(std::mem::size_of::<T>(), std::mem::size_of::<*mut c_void>());
            unsafe { std::mem::transmute_copy(&s) }
        }
    }
    impl Drop for Library {
        fn drop(&mut self) {
            unsafe {
                dlclose(self.0);
            }
        }
    }
    pub struct Model {
        _lib: Library,
        model: *mut c_void,
        destroy: Destroy,
        gradient: Gradient,
        free: Free,
    }
    fn error(p: *mut c_char, free: Free) -> ! {
        if p.is_null() {
            panic!("BridgeStan error without message");
        }
        let s = unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned();
        unsafe { free(p) };
        panic!("{s}");
    }
    impl Model {
        pub fn new(path: &Path, x: &[[f64; K]], y: &[f64]) -> Self {
            let lib = Library::new(path);
            let construct: Construct = unsafe { lib.symbol("bs_model_construct") };
            let destroy: Destroy = unsafe { lib.symbol("bs_model_destruct") };
            let info: Info = unsafe { lib.symbol("bs_model_info") };
            let count: Count = unsafe { lib.symbol("bs_param_unc_num") };
            let names: Info = unsafe { lib.symbol("bs_param_unc_names") };
            let gradient: Gradient = unsafe { lib.symbol("bs_log_density_gradient") };
            let free: Free = unsafe { lib.symbol("bs_free_error_msg") };
            // BridgeStan accepts JSON data directly (string starts with '{').
            let data = CString::new(format!(
                "{{\"N\":{},\"K\":{K},\"X\":{x:?},\"y\":{y:?}}}",
                x.len()
            ))
            .unwrap();
            let mut err = ptr::null_mut();
            let model = unsafe { construct(data.as_ptr(), 1234, &mut err) };
            if model.is_null() {
                error(err, free)
            }
            let ans = Self {
                _lib: lib,
                model,
                destroy,
                gradient,
                free,
            };
            let info = unsafe { CStr::from_ptr(info(model)) }.to_string_lossy();
            assert!(
                info.contains("Stan version: 2.40.0") && info.contains("--O1"),
                "wrong Stan build: {info}"
            );
            assert_eq!(unsafe { count(model) }, K as c_int);
            assert_eq!(
                unsafe { CStr::from_ptr(names(model)) }.to_bytes(),
                b"beta.1,beta.2,beta.3,beta.4"
            );
            eprintln!("{info}");
            ans
        }
        pub fn eval(&self, x: &[f64; K]) -> (f64, [f64; K]) {
            let mut v = 0.;
            let mut g = [0.; K];
            let mut err = ptr::null_mut();
            if unsafe {
                (self.gradient)(
                    self.model,
                    false,
                    true,
                    x.as_ptr(),
                    &mut v,
                    g.as_mut_ptr(),
                    &mut err,
                )
            } != 0
            {
                error(err, self.free)
            }
            (v, g)
        }
    }
    impl Drop for Model {
        fn drop(&mut self) {
            unsafe { (self.destroy)(self.model) }
        }
    }
}

#[cfg(not(target_os = "linux"))]
mod stan {
    use super::*;
    use std::path::Path;
    pub struct Model;
    impl Model {
        pub fn new(_: &Path, _: &[[f64; K]], _: &[f64]) -> Self {
            panic!("Optional Stan benchmark is Linux-only")
        }
        pub fn eval(&self, _: &[f64; K]) -> (f64, [f64; K]) {
            unreachable!()
        }
    }
}
fn main() {
    let stan_path = std::env::args_os().nth(1).map(std::path::PathBuf::from);
    println!("n,points,repeats,v3_prepare_us,v4_packed_prepare_us,v4_full_prepare_us,stan_prepare_us,v3_us,v4_packed_us,v4_full_us,stan_us,v3_buffer_bytes,v4_packed_buffer_bytes,v4_full_buffer_bytes,v4_plan_bytes,v4_full_plan_bytes,v4_registers,v4_primal_slots,v4_full_primal_slots,v4_adjoints,v3_alloc_calls,v4_packed_alloc_calls,v4_full_alloc_calls,max_value_abs_error,max_gradient_abs_error,bulk_prepare_us,fused_prepare_us,bulk_us,fused_us,bulk_buffer_bytes,fused_buffer_bytes,bulk_metadata_bytes,fused_metadata_bytes,bulk_constant_bytes,fused_constant_bytes,bulk_alloc_calls,fused_alloc_calls,bulk_primal_slots,bulk_adj_slots,bulk_full_primal_slots,bulk_full_adj_slots");
    for n in [100, 1000, 5000] {
        let mut rng = 901u64 + n as u64;
        let mut rand = || {
            rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
            ((rng >> 32) % 2001) as f64 / 1009. - 1.
        };
        let x = (0..n)
            .map(|_| std::array::from_fn(|_| rand()))
            .collect::<Vec<[f64; K]>>();
        let y = (0..n).map(|_| rand()).collect::<Vec<_>>();
        let points = (0..POINTS)
            .map(|_| std::array::from_fn(|_| rand()))
            .collect::<Vec<[f64; K]>>();
        let inputs = points
            .iter()
            .map(|p| p.map(Value::Real))
            .collect::<Vec<_>>();
        let (ops, output) = graph(&x, &y);
        let (text, data) = wire(&x, &y);
        let (p3, t3) = elapsed(|| Prepared::prepare(&text, &data, Policy::Ordered).unwrap());
        let (p4, t4) = elapsed(|| Plan::prepare(&[ACTIVE; K], &ops, output, true).unwrap());
        let (full, tf) = elapsed(|| Plan::prepare(&[ACTIVE; K], &ops, output, false).unwrap());
        let (stan, ts) = elapsed(|| stan_path.as_ref().map(|p| stan::Model::new(p, &x, &y)));
        let matrix = x.iter().flatten().copied().collect::<Vec<_>>();
        let bi = [bulk::Input {
            shape: bulk::Shape::Vector(K),
            active: true,
        }];
        let bo = [
            bulk::Op::MatVec {
                input: 0,
                rows: n,
                matrix: &matrix,
            },
            bulk::Op::Constant(bulk::Shape::Vector(n), &y),
            bulk::Op::Sub(1, 2),
            bulk::Op::NegHalfSquaredNorm(3),
        ];
        let fo = [bulk::Op::FixedNormal {
            input: 0,
            rows: n,
            matrix: &matrix,
            y: &y,
        }];
        let (bp, tb) = elapsed(|| bulk::Plan::prepare(&bi, &bo, 4, true).unwrap());
        let (fp, tfs) = elapsed(|| bulk::Plan::prepare(&bi, &fo, 1, true).unwrap());
        let bf = bulk::Plan::prepare(&bi, &bo, 4, false).unwrap();
        let mut wb = bp.workspace();
        let mut wn = fp.workspace();
        let mut w3 = GradientWorkspace::default();
        let mut w4 = p4.workspace();
        let mut wf = full.workspace();
        let mut err_v = 0f64;
        let mut err_g = 0f64;
        for (q, v) in points.iter().zip(&inputs) {
            let (a, g) = p3.gradient_with_workspace(&mut w3, q, &[1.]).unwrap();
            let (b, h) = w4.gradient(v).unwrap();
            let (c, i) = wf.gradient(v).unwrap();
            assert_eq!(b.to_bits(), c.to_bits());
            assert!(h.iter().zip(i).all(|(x, y)| x.to_bits() == y.to_bits()));
            err_v = err_v.max(compare(a, b));
            for (&x, &y) in g.iter().zip(h) {
                err_g = err_g.max(compare(x, y));
            }
            let (bv, bg) = wb.gradient(q).unwrap();
            let (fv, fg) = wn.gradient(q).unwrap();
            err_v = err_v.max(compare(b, bv)).max(compare(b, fv));
            for ((&x, &y), &z) in h.iter().zip(bg).zip(fg) {
                err_g = err_g.max(compare(x, y)).max(compare(x, z));
            }
            if let Some(s) = &stan {
                let (v, g) = s.eval(q);
                err_v = err_v.max(compare(b, v));
                for (&x, y) in h.iter().zip(g) {
                    err_g = err_g.max(compare(x, y));
                }
            }
        }
        let bytes = [
            w3.allocated_buffer_bytes(),
            w4.allocated_buffer_bytes(),
            wf.allocated_buffer_bytes(),
        ];
        let bulk_bytes = [wb.buffer_bytes(), wn.buffer_bytes()];
        let mut f3 = || {
            for q in &points {
                black_box(
                    p3.gradient_with_workspace(&mut w3, black_box(q), &[1.])
                        .unwrap(),
                );
            }
        };
        let mut f4 = || {
            for v in &inputs {
                black_box(w4.gradient(black_box(v)).unwrap());
            }
        };
        let mut ff = || {
            for v in &inputs {
                black_box(wf.gradient(black_box(v)).unwrap());
            }
        };
        let mut fs = || {
            if let Some(s) = &stan {
                for q in &points {
                    black_box(s.eval(black_box(q)));
                }
            }
        };
        let mut fb = || {
            for q in &points {
                black_box(wb.gradient(black_box(q)).unwrap());
            }
        };
        let mut fnormal = || {
            for q in &points {
                black_box(wn.gradient(black_box(q)).unwrap());
            }
        };
        let alloc = [
            allocs(&mut f3),
            allocs(&mut f4),
            allocs(&mut ff),
            allocs(&mut fb),
            allocs(&mut fnormal),
        ];
        let fs_arr: [&mut dyn FnMut(); 6] =
            [&mut f3, &mut f4, &mut ff, &mut fb, &mut fnormal, &mut fs];
        let mut times: [Vec<f64>; 6] = std::array::from_fn(|_| Vec::with_capacity(REPEATS));
        let modes = if stan.is_some() { 6 } else { 5 };
        for rep in 0..REPEATS {
            for j in 0..modes {
                let k = (j + rep) % modes;
                let t = Instant::now();
                fs_arr[k]();
                times[k].push(t.elapsed().as_secs_f64() * 1e6 / POINTS as f64);
            }
        }
        let timings = times
            .each_mut()
            .map(|xs| if xs.is_empty() { f64::NAN } else { median(xs) });
        let a = p4.stats();
        let f = full.stats();
        let values = [
            n.to_string(),
            POINTS.to_string(),
            REPEATS.to_string(),
            format!("{t3:.3}"),
            format!("{t4:.3}"),
            format!("{tf:.3}"),
            format!("{:.3}", if stan.is_some() { ts } else { f64::NAN }),
            format!("{:.4}", timings[0]),
            format!("{:.4}", timings[1]),
            format!("{:.4}", timings[2]),
            format!("{:.4}", timings[5]),
            bytes[0].to_string(),
            bytes[1].to_string(),
            bytes[2].to_string(),
            p4.allocated_plan_bytes().to_string(),
            full.allocated_plan_bytes().to_string(),
            a.registers.to_string(),
            a.capacities[0].to_string(),
            f.capacities[0].to_string(),
            a.adjoints.to_string(),
            alloc[0].to_string(),
            alloc[1].to_string(),
            alloc[2].to_string(),
            format!("{err_v:.9e}"),
            format!("{err_g:.9e}"),
            format!("{tb:.3}"),
            format!("{tfs:.3}"),
            format!("{:.4}", timings[3]),
            format!("{:.4}", timings[4]),
            bulk_bytes[0].to_string(),
            bulk_bytes[1].to_string(),
            bp.metadata_bytes().to_string(),
            fp.metadata_bytes().to_string(),
            bp.constant_bytes().to_string(),
            fp.constant_bytes().to_string(),
            alloc[3].to_string(),
            alloc[4].to_string(),
            bp.stats().primal_slots.to_string(),
            bp.stats().adjoint_slots.to_string(),
            bf.stats().primal_slots.to_string(),
            bf.stats().adjoint_slots.to_string(),
        ];
        println!("{}", values.join(","));
    }
}
