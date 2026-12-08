//! Matched fixed normal / GLM benchmarks; optional Linux BridgeStan builds.
//! The AD-Hessian build is distinct from the ordinary O2/O3 gradient builds.
use axiomad_v2::v4_bulk::{Family, Input, Op, Plan, Shape};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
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
    type Hvp = unsafe extern "C" fn(
        *const c_void,
        bool,
        bool,
        *const f64,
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
        hvp: Hvp,
        dim: usize,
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
        pub fn new(path: &Path, json: &str, dim: usize, ad: bool) -> Self {
            let lib = Library::new(path);
            let construct: Construct = unsafe { lib.symbol("bs_model_construct") };
            let destroy: Destroy = unsafe { lib.symbol("bs_model_destruct") };
            let info: Info = unsafe { lib.symbol("bs_model_info") };
            let count: Count = unsafe { lib.symbol("bs_param_unc_num") };
            let names: Info = unsafe { lib.symbol("bs_param_unc_names") };
            let gradient: Gradient = unsafe { lib.symbol("bs_log_density_gradient") };
            let free: Free = unsafe { lib.symbol("bs_free_error_msg") };
            let hvp: Hvp = unsafe { lib.symbol("bs_log_density_hessian_vector_product") };
            let data = CString::new(json).unwrap();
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
                hvp,
                dim,
                free,
            };
            let info = unsafe { CStr::from_ptr(info(model)) }.to_string_lossy();
            assert!(
                info.contains("BridgeStan version: 2.9.0")
                    && info.contains("Stan version: 2.40.0")
                    && info.contains("--O1"),
                "wrong Stan build: {info}"
            );
            assert_eq!(unsafe { count(model) }, dim as c_int);
            assert!(info.contains(if ad {
                "BRIDGESTAN_AD_HESSIAN=true"
            } else {
                "BRIDGESTAN_AD_HESSIAN=false"
            }));
            assert_eq!(
                unsafe { CStr::from_ptr(names(model)) }.to_bytes(),
                if dim == K {
                    &b"beta.1,beta.2,beta.3,beta.4"[..]
                } else {
                    &b"beta.1,beta.2,beta.3,beta.4,log_scale.1"[..]
                }
            );
            eprintln!("{info}");
            ans
        }
        pub fn eval(&self, x: &[f64]) -> (f64, [f64; 5]) {
            assert_eq!(x.len(), self.dim);
            let mut v = 0.;
            let mut g = [0.; 5];
            let mut err = ptr::null_mut();
            if unsafe {
                (self.gradient)(
                    self.model,
                    true,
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
        // BridgeStan's HVP API returns value and H*v, not gradient. Measure
        // both calls to match our single value+gradient+HVP operation.
        pub fn mixed(&self, x: &[f64], d: &[f64]) -> (f64, [f64; 5], [f64; 5]) {
            assert_eq!(x.len(), self.dim);
            assert_eq!(d.len(), self.dim);
            let (v, g) = self.eval(x);
            let mut value = 0.;
            let mut h = [0.; 5];
            let mut err = ptr::null_mut();
            if unsafe {
                (self.hvp)(
                    self.model,
                    true,
                    true,
                    x.as_ptr(),
                    d.as_ptr(),
                    &mut value,
                    h.as_mut_ptr(),
                    &mut err,
                )
            } != 0
            {
                error(err, self.free)
            }
            (v, g, h)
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
    use std::path::Path;
    pub struct Model;
    impl Model {
        pub fn new(_: &Path, _: &str, _: usize, _: bool) -> Self {
            panic!("Optional Stan benchmark is Linux-only")
        }
        pub fn eval(&self, _: &[f64]) -> (f64, [f64; 5]) {
            unreachable!()
        }
        pub fn mixed(&self, _: &[f64], _: &[f64]) -> (f64, [f64; 5], [f64; 5]) {
            unreachable!()
        }
    }
}
fn main() {
    // Optional argument: directory with six separately compiled models.
    let root = std::env::args_os().nth(1).map(std::path::PathBuf::from);
    println!("family,n,dim,points,repeats,batch_passes,prepare_us,v4_gradient_us,v4_mixed_us,stan_o2_gradient_us,stan_o3_gradient_us,stan_ad_o3_gradient_us,stan_ad_o3_value_grad_hvp_us,v4_gradient_bytes,v4_mixed_bytes,metadata_bytes,fixed_data_bytes,gradient_allocs,mixed_allocs,max_value_error,max_gradient_error,max_hvp_error");
    for (name, family) in [
        ("fixed_normal", None),
        ("normal_log_scale", Some(Family::NormalLogScale)),
        ("bernoulli_logit", Some(Family::BernoulliLogit)),
        ("poisson_log", Some(Family::PoissonLog)),
    ] {
        for n in [100, 1000, 5000] {
            let normal = family == Some(Family::NormalLogScale);
            let dim = K + usize::from(normal);
            let mut seed = 901u64 + n as u64;
            let mut rand = || {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                ((seed >> 32) % 2001) as f64 / 1009. - 1.
            };
            let x = (0..n)
                .map(|_| std::array::from_fn(|_| rand()))
                .collect::<Vec<[f64; K]>>();
            let yr = (0..n).map(|_| rand()).collect::<Vec<_>>();
            let counts = (0..n)
                .map(|i| {
                    if family == Some(Family::PoissonLog) {
                        (i % 7) as i32
                    } else {
                        (i % 2) as i32
                    }
                })
                .collect::<Vec<_>>();
            let y = if matches!(family, Some(Family::BernoulliLogit | Family::PoissonLog)) {
                counts.iter().map(|&v| f64::from(v)).collect()
            } else {
                yr.clone()
            };
            let pts = (0..POINTS)
                .map(|_| (0..dim).map(|_| rand()).collect::<Vec<_>>())
                .collect::<Vec<_>>();
            let dirs = (0..POINTS)
                .map(|_| (0..dim).map(|_| rand()).collect::<Vec<_>>())
                .collect::<Vec<_>>();
            let matrix = x.iter().flatten().copied().collect::<Vec<_>>();
            let mut inputs = vec![Input {
                shape: Shape::Vector(K),
                active: true,
            }];
            if normal {
                inputs.push(Input {
                    shape: Shape::Scalar,
                    active: true,
                });
            }
            let op = if let Some(family) = family {
                Op::Glm {
                    family,
                    input: 0,
                    log_scale: normal.then_some(1),
                    rows: n,
                    matrix: &matrix,
                    y: &y,
                }
            } else {
                Op::FixedNormal {
                    input: 0,
                    rows: n,
                    matrix: &matrix,
                    y: &y,
                }
            };
            let (p, tp) = elapsed(|| Plan::prepare(&inputs, &[op], inputs.len(), true).unwrap());
            let mut w = p.workspace();
            let mut mixed = p.mixed_workspace();
            let json = if let Some(family) = family {
                let f = match family {
                    Family::NormalLogScale => 0,
                    Family::BernoulliLogit => 1,
                    Family::PoissonLog => 2,
                };
                format!("{{\"N\":{n},\"K\":{K},\"family\":{f},\"X\":{x:?},\"y\":{yr:?},\"counts\":{counts:?}}}")
            } else {
                format!("{{\"N\":{n},\"K\":{K},\"X\":{x:?},\"y\":{y:?}}}")
            };
            let prefix = if family.is_some() { "glm" } else { "fixed" };
            let model = |suffix: &str, ad| {
                root.as_ref().map(|r| {
                    stan::Model::new(
                        &r.join(format!("{prefix}_{suffix}_model.so")),
                        &json,
                        dim,
                        ad,
                    )
                })
            };
            let o2 = model("o2", false);
            let o3 = model("o3", false);
            let ad = model("ad_o3", true);
            let mut ev = 0f64;
            let mut eg = 0f64;
            let mut eh = 0f64;
            for (q, d) in pts.iter().zip(&dirs) {
                let (v, g) = w.gradient(q).unwrap();
                let (vv, gg, h) = mixed.hvp(q, d).unwrap();
                assert_eq!(v.to_bits(), vv.to_bits());
                for (&a, &b) in g.iter().zip(gg) {
                    assert_eq!(a.to_bits(), b.to_bits());
                }
                for s in [&o2, &o3, &ad].into_iter().flatten() {
                    let (v2, g2) = s.eval(q);
                    ev = ev.max(compare(v, v2));
                    for j in 0..dim {
                        eg = eg.max(compare(g[j], g2[j]));
                    }
                }
                if let Some(s) = &ad {
                    let (v2, g2, h2) = s.mixed(q, d);
                    ev = ev.max(compare(v, v2));
                    for j in 0..dim {
                        eg = eg.max(compare(g[j], g2[j]));
                        eh = eh.max(compare(h[j], h2[j]));
                    }
                }
            }
            let bytes = [w.buffer_bytes(), mixed.buffer_bytes()];
            let passes = if n == 100 {
                8
            } else if n == 1000 {
                2
            } else {
                1
            };
            let mut g = || {
                for _ in 0..passes {
                    for q in &pts {
                        black_box(w.gradient(black_box(q)).unwrap());
                    }
                }
            };
            let mut h = || {
                for _ in 0..passes {
                    for (q, d) in pts.iter().zip(&dirs) {
                        black_box(mixed.hvp(black_box(q), black_box(d)).unwrap());
                    }
                }
            };
            let mut s2 = || {
                if let Some(s) = &o2 {
                    for _ in 0..passes {
                        for q in &pts {
                            black_box(s.eval(black_box(q)));
                        }
                    }
                }
            };
            let mut s3 = || {
                if let Some(s) = &o3 {
                    for _ in 0..passes {
                        for q in &pts {
                            black_box(s.eval(black_box(q)));
                        }
                    }
                }
            };
            let mut sa = || {
                if let Some(s) = &ad {
                    for _ in 0..passes {
                        for q in &pts {
                            black_box(s.eval(black_box(q)));
                        }
                    }
                }
            };
            let mut sh = || {
                if let Some(s) = &ad {
                    for _ in 0..passes {
                        for (q, d) in pts.iter().zip(&dirs) {
                            black_box(s.mixed(black_box(q), black_box(d)));
                        }
                    }
                }
            };
            let alloc = [allocs(&mut g), allocs(&mut h)];
            assert_eq!(alloc, [0, 0]);
            let modes = if root.is_some() { 6 } else { 2 };
            let fs: [&mut dyn FnMut(); 6] = [&mut g, &mut h, &mut s2, &mut s3, &mut sa, &mut sh];
            let mut times: [Vec<f64>; 6] = std::array::from_fn(|_| Vec::with_capacity(REPEATS));
            for rep in 0..REPEATS {
                for j in 0..modes {
                    let k = (j + rep) % modes;
                    let t = Instant::now();
                    fs[k]();
                    times[k].push(t.elapsed().as_secs_f64() * 1e6 / (POINTS * passes) as f64);
                }
            }
            let t = times
                .each_mut()
                .map(|v| if v.is_empty() { f64::NAN } else { median(v) });
            println!("{name},{n},{dim},{POINTS},{REPEATS},{passes},{tp:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{:.4},{},{},{},{},{},{},{:.9e},{:.9e},{:.9e}",t[0],t[1],t[2],t[3],t[4],t[5],bytes[0],bytes[1],p.metadata_bytes(),p.constant_bytes(),alloc[0],alloc[1],if root.is_some(){ev}else{f64::NAN},if root.is_some(){eg}else{f64::NAN},if root.is_some(){eh}else{f64::NAN});
        }
    }
}
