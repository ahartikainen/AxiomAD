//! SIMD across independent lanes, preserving the per-lane operation order.
use super::Dual;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Kernel {
    Scalar,
    #[default]
    Auto,
}
impl Kernel {
    pub fn avx2_available() -> bool {
        #[cfg(target_arch = "x86_64")]
        {
            std::arch::is_x86_feature_detected!("avx2")
        }
        #[cfg(not(target_arch = "x86_64"))]
        {
            false
        }
    }
}

pub(super) fn axpy(y: &mut [Dual], x: &[Dual], a: Dual, kernel: Kernel) {
    debug_assert_eq!(y.len(), x.len());
    #[cfg(target_arch = "x86_64")]
    if kernel == Kernel::Auto && y.len() >= 4 && Kernel::avx2_available() {
        // SAFETY: feature detection, equal slices, repr(C) two-f64 Dual,
        // unaligned loads of exactly two complete elements, disjoint slices.
        unsafe { avx2(y, x, a) };
        return;
    }
    let _ = kernel;
    for (y, &x) in y.iter_mut().zip(x) {
        *y = y.add(a.mul(x));
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn avx2(y: &mut [Dual], x: &[Dual], a: Dual) {
    use std::arch::x86_64::*;
    let av = _mm256_set1_pd(a.v);
    let ad = _mm256_set1_pd(a.d);
    let even = y.len() / 2 * 2;
    for i in (0..even).step_by(2) {
        let xx = _mm256_loadu_pd(x.as_ptr().add(i).cast());
        let yy = _mm256_loadu_pd(y.as_ptr().add(i).cast());
        let prod = _mm256_mul_pd(av, xx);
        let xd = _mm256_permute_pd::<0>(xx);
        let d = _mm256_add_pd(_mm256_mul_pd(ad, xd), prod);
        let z = _mm256_blend_pd::<10>(prod, d);
        _mm256_storeu_pd(y.as_mut_ptr().add(i).cast(), _mm256_add_pd(yy, z));
    }
    for i in even..y.len() {
        y[i] = y[i].add(a.mul(x[i]));
    }
}
