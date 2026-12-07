//! Version 1 C ABI, synchronous and caller-owned. No global mutable state.
//! Pointers must obey the C contract; this is not an untrusted-pointer sandbox.
use crate::structured::{GradientWorkspace, Kernel, Policy, Prepared, Workspace};
use crate::EvalResult;
use std::panic::{catch_unwind, AssertUnwindSafe};

struct Handle {
    plan: Prepared,
    workspace: Workspace,
    gradient_workspace: GradientWorkspace,
}
const MAX_BUFFER: usize = 6_000_000;

fn report(error: *mut u8, cap: usize, msg: &str) {
    if error.is_null() || cap == 0 {
        return;
    }
    let n = msg.len().min(cap - 1);
    // SAFETY: caller provides a writable buffer of at least cap bytes,
    // disjoint from all other inputs, handles, and outputs.
    unsafe {
        std::ptr::copy_nonoverlapping(msg.as_ptr(), error, n);
        *error.add(n) = 0;
    }
}
fn guarded<T>(error: *mut u8, cap: usize, f: impl FnOnce() -> EvalResult<T>) -> Option<T> {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(Ok(v)) => {
            report(error, cap, "");
            Some(v)
        }
        Ok(Err(e)) => {
            report(error, cap, &e);
            None
        }
        Err(_) => {
            report(error, cap, "native panic");
            None
        }
    }
}
unsafe fn input<'a, T>(ptr: *const T, n: usize) -> EvalResult<&'a [T]> {
    if n == 0 {
        return Ok(&[]);
    }
    if ptr.is_null() || !ptr.is_aligned() {
        return Err("invalid input pointer".into());
    }
    // SAFETY: caller guarantees a readable initialized allocation of n T values.
    Ok(unsafe { std::slice::from_raw_parts(ptr, n) })
}

#[no_mangle]
pub extern "C" fn axd_abi_version() -> u32 {
    1
}

/// # Safety
/// Nonempty input buffers must be readable for their declared lengths. Error
/// must be null (no error text) or writable for cap bytes. Buffers must not alias
/// writable storage. Return is an exclusively owned handle or null on error.
#[no_mangle]
pub unsafe extern "C" fn axd_prepare(
    text: *const u8,
    text_len: usize,
    data: *const f64,
    data_len: usize,
    policy: u32,
    error: *mut u8,
    cap: usize,
) -> *mut std::ffi::c_void {
    guarded(error, cap, || {
        if text_len > 64 * 1024 * 1024 || data_len > crate::LIMIT {
            return Err("input limit".into());
        }
        let text =
            std::str::from_utf8(unsafe { input(text, text_len)? }).map_err(|_| "invalid UTF-8")?;
        let data = unsafe { input(data, data_len)? };
        let policy = match policy {
            0 => Policy::Ordered,
            1 => Policy::Reassociate,
            _ => return Err("invalid policy".into()),
        };
        let plan = Prepared::prepare(text, data, policy)?;
        Ok(Box::into_raw(Box::new(Handle {
            plan,
            workspace: Workspace::default(),
            gradient_workspace: GradientWorkspace::default(),
        }))
        .cast())
    })
    .unwrap_or(std::ptr::null_mut())
}

/// # Safety
/// `handle` must be a live axd_prepare handle, used exclusively for this call.
/// `sizes` is a disjoint writable array of exactly 3 usize values.
#[no_mangle]
pub unsafe extern "C" fn axd_sizes(handle: *mut std::ffi::c_void, sizes: *mut usize) -> i32 {
    if handle.is_null() || sizes.is_null() || !sizes.is_aligned() {
        return 1;
    }
    let h = unsafe { &*handle.cast::<Handle>() };
    let s = [
        h.plan.parameter_count(),
        h.plan.input_shapes().iter().sum(),
        h.plan.output_size(),
    ];
    unsafe {
        std::ptr::copy_nonoverlapping(s.as_ptr(), sizes, 3);
    }
    0
}

/// # Safety
/// A live, exclusively accessed handle. Input/output buffers must be disjoint,
/// properly aligned, and valid for their declared lengths. No concurrent free
/// or mutation. Layout is [params, inputs, direction, seed, input_direction,
/// seed_direction]; output is [value, jvp, gradient, hvp, input_gradient, input_hvp].
#[no_mangle]
pub unsafe extern "C" fn axd_run(
    handle: *mut std::ffi::c_void,
    src: *const f64,
    src_len: usize,
    dst: *mut f64,
    dst_len: usize,
    error: *mut u8,
    cap: usize,
) -> i32 {
    if guarded(error, cap, || {
        if handle.is_null() || src_len > MAX_BUFFER || dst_len > MAX_BUFFER {
            return Err("invalid handle or buffer size".into());
        }
        let h = unsafe { &mut *handle.cast::<Handle>() };
        let p = h.plan.parameter_count();
        let n = h.plan.input_shapes().iter().sum::<usize>();
        let m = h.plan.output_size();
        let need = 2 * (p + n + m);
        if src_len != need || dst_len != need {
            return Err("buffer shape mismatch".into());
        }
        let input = unsafe { input(src, src_len)? };
        if need > 0 && (dst.is_null() || !dst.is_aligned()) {
            return Err("invalid output pointer".into());
        }
        let r = h.plan.run_with_workspace(
            &mut h.workspace,
            Kernel::Auto,
            &input[..p],
            &input[p..p + n],
            &input[p + n..2 * p + n],
            &input[2 * p + n..2 * p + n + m],
            &input[2 * p + n + m..2 * p + 2 * n + m],
            &input[2 * p + 2 * n + m..],
        )?;
        let mut off = 0;
        for v in [
            &r.value,
            &r.jvp,
            &r.gradient,
            &r.hvp,
            &r.input_gradient,
            &r.input_hvp,
        ] {
            if !v.is_empty() {
                unsafe {
                    std::ptr::copy_nonoverlapping(v.as_ptr(), dst.add(off), v.len());
                }
            }
            off += v.len();
        }
        Ok(())
    })
    .is_some()
    {
        0
    } else {
        1
    }
}

/// Scalar target value and parameter gradient; src=[params,inputs], dst=[value,gradient].
/// # Safety
/// Same pointer, alignment, exclusivity and disjointness contract as axd_run.
#[no_mangle]
pub unsafe extern "C" fn axd_gradient(
    handle: *mut std::ffi::c_void,
    src: *const f64,
    src_len: usize,
    dst: *mut f64,
    dst_len: usize,
    error: *mut u8,
    cap: usize,
) -> i32 {
    if guarded(error, cap, || {
        if handle.is_null() || src_len > MAX_BUFFER || dst_len > MAX_BUFFER {
            return Err("invalid gradient buffer".into());
        }
        let h = unsafe { &mut *handle.cast::<Handle>() };
        let p = h.plan.parameter_count();
        let n = h.plan.input_shapes().iter().sum::<usize>();
        if src_len != p + n || dst_len != p + 1 || dst.is_null() || !dst.is_aligned() {
            return Err("gradient buffer shape mismatch".into());
        }
        let input = unsafe { input(src, src_len)? };
        let (v, g) =
            h.plan
                .gradient_with_workspace(&mut h.gradient_workspace, &input[..p], &input[p..])?;
        unsafe {
            *dst = v;
            if p > 0 {
                std::ptr::copy_nonoverlapping(g.as_ptr(), dst.add(1), p);
            }
        }
        Ok(())
    })
    .is_some()
    {
        0
    } else {
        1
    }
}

/// Diagnostic version of axd_run. Four phase durations (ns) are written to
/// `times`: init, forward, reverse, coefficient reverse/output extraction.
/// # Safety
/// Same contract as axd_run, plus a disjoint writable array of four u64s.
#[no_mangle]
pub unsafe extern "C" fn axd_profile(
    handle: *mut std::ffi::c_void,
    src: *const f64,
    src_len: usize,
    dst: *mut f64,
    dst_len: usize,
    times: *mut u64,
    error: *mut u8,
    cap: usize,
) -> i32 {
    if guarded(error, cap, || {
        if handle.is_null()
            || src_len > MAX_BUFFER
            || dst_len > MAX_BUFFER
            || times.is_null()
            || !times.is_aligned()
        {
            return Err("invalid profile buffers".into());
        }
        let h = unsafe { &mut *handle.cast::<Handle>() };
        let p = h.plan.parameter_count();
        let n = h.plan.input_shapes().iter().sum::<usize>();
        let m = h.plan.output_size();
        let need = 2 * (p + n + m);
        if src_len != need || dst_len != need || (need > 0 && (dst.is_null() || !dst.is_aligned()))
        {
            return Err("buffer shape mismatch".into());
        }
        let input = unsafe { input(src, src_len)? };
        let (r, t) = h.plan.profile_with_workspace(
            &mut h.workspace,
            Kernel::Auto,
            &input[..p],
            &input[p..p + n],
            &input[p + n..2 * p + n],
            &input[2 * p + n..2 * p + n + m],
            &input[2 * p + n + m..2 * p + 2 * n + m],
            &input[2 * p + 2 * n + m..],
        )?;
        let mut off = 0;
        for v in [
            &r.value,
            &r.jvp,
            &r.gradient,
            &r.hvp,
            &r.input_gradient,
            &r.input_hvp,
        ] {
            if !v.is_empty() {
                unsafe {
                    std::ptr::copy_nonoverlapping(v.as_ptr(), dst.add(off), v.len());
                }
            }
            off += v.len();
        }
        unsafe {
            std::ptr::copy_nonoverlapping(t.as_ptr(), times, 4);
        }
        Ok(())
    })
    .is_some()
    {
        0
    } else {
        1
    }
}

/// # Safety
/// A null pointer or a live exclusively owned axd_prepare handle. A nonnull
/// handle must be freed exactly once, with no calls in flight.
#[no_mangle]
pub unsafe extern "C" fn axd_free(handle: *mut std::ffi::c_void) {
    if !handle.is_null() {
        unsafe {
            drop(Box::from_raw(handle.cast::<Handle>()));
        }
    }
}
