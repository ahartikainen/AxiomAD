//! Explicit, ordered lane kernels. No FMA or horizontal reassociation.
//! All pointer operations are confined to checked, disjoint slices supplied
//! by the arena evaluator. Feature detection occurs when a workspace is made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimdBackend {
    Scalar,
    Avx2,
    Avx512,
}
impl SimdBackend {
    pub fn available(self) -> bool {
        match self {
            Self::Scalar => true,
            Self::Avx2 => {
                #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
                {
                    std::is_x86_feature_detected!("avx2")
                }
                #[cfg(not(any(target_arch = "x86", target_arch = "x86_64")))]
                {
                    false
                }
            }
            Self::Avx512 => {
                #[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
                {
                    std::is_x86_feature_detected!("avx512f")
                }
                #[cfg(not(all(
                    feature = "avx512",
                    any(target_arch = "x86", target_arch = "x86_64")
                )))]
                {
                    false
                }
            }
        }
    }
    pub fn best() -> Self {
        [Self::Avx512, Self::Avx2, Self::Scalar]
            .into_iter()
            .find(|b| b.available())
            .unwrap()
    }
}
/// A private capability token: only successful runtime feature detection
/// can construct a non-scalar backend. Safe lane functions cannot receive an
/// unchecked public enum, including through other native modules.
#[derive(Clone, Copy)]
pub(super) struct AdmittedBackend(SimdBackend);
impl AdmittedBackend {
    pub(super) const SCALAR: Self = Self(SimdBackend::Scalar);
    pub(super) fn new(backend: SimdBackend) -> Option<Self> {
        backend.available().then_some(Self(backend))
    }
    pub(super) fn best() -> Self {
        Self(SimdBackend::best())
    }
    pub(super) fn get(self) -> SimdBackend {
        self.0
    }
}
// Operations: add, subtract, multiply, scale, scaled accumulation,
// elementwise product accumulation. Preserve scalar operand order.
pub(super) const ADD: u8 = crate::native_guards::LANE_ADD;
pub(super) const SUB: u8 = crate::native_guards::LANE_SUB;
pub(super) const MUL: u8 = crate::native_guards::LANE_MUL;
pub(super) const SCALE: u8 = crate::native_guards::LANE_SCALE;
pub(super) const AXPY: u8 = crate::native_guards::LANE_AXPY;
pub(super) const ACC_MUL: u8 = crate::native_guards::LANE_ACC_MUL;
#[inline]
pub(super) fn scalar<const OP: u8, T>(out: &mut [T], a: &[T], b: &[T], w: T)
where
    T: crate::native_guards::ScalarArithmetic,
{
    for ((o, &x), &y) in out.iter_mut().zip(a).zip(b) {
        *o = crate::native_guards::lane_value(OP, *o, x, y, w)
            .expect("invalid scalar lane opcode");
    }
}
#[inline]
pub(super) fn apply<const OP: u8>(
    backend: AdmittedBackend,
    out: &mut [f64],
    a: &[f64],
    b: &[f64],
    w: f64,
) {
    assert_eq!(out.len(), a.len());
    assert_eq!(out.len(), b.len());
    // Backend is admitted by Plan::workspace_with_backend or chosen by best().
    // Safety: the caller holds exclusive destination and shared source slices,
    // length checks precede vector loads, and only complete chunks are accessed.
    let n = match backend.get() {
        #[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
        SimdBackend::Avx512 if out.len() >= 32 => unsafe { avx512::<OP>(out, a, b, w) },
        #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
        SimdBackend::Avx2 if out.len() >= 16 => unsafe { avx2::<OP>(out, a, b, w) },
        _ => 0,
    };
    scalar::<OP, _>(&mut out[n..], &a[n..], &b[n..], w);
}
#[cfg(target_arch = "x86")]
use std::arch::x86::*;
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
unsafe fn avx2<const OP: u8>(out: &mut [f64], a: &[f64], b: &[f64], w: f64) -> usize {
    let n = out.len() / 4 * 4;
    let w = _mm256_set1_pd(w);
    for i in (0..n).step_by(4) {
        // All four lanes are within the checked slices, no alignment required.
        unsafe {
            let x = _mm256_loadu_pd(a.as_ptr().add(i));
            let y = _mm256_loadu_pd(b.as_ptr().add(i));
            let dst = out.as_mut_ptr().add(i);
            let z = match OP {
                ADD => _mm256_add_pd(x, y),
                SUB => _mm256_sub_pd(x, y),
                MUL => _mm256_mul_pd(x, y),
                SCALE => _mm256_mul_pd(w, x),
                AXPY => _mm256_add_pd(_mm256_loadu_pd(dst), _mm256_mul_pd(w, x)),
                ACC_MUL => _mm256_add_pd(_mm256_loadu_pd(dst), _mm256_mul_pd(x, y)),
                _ => unreachable!(),
            };
            _mm256_storeu_pd(dst, z);
        }
    }
    n
}
// AVX-512 intrinsics are stable starting in Rust 1.89. Keep the default
// build's 1.85 MSRV; this optional feature requires the newer compiler.
#[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
#[clippy::msrv = "1.89"]
#[target_feature(enable = "avx512f")]
unsafe fn avx512<const OP: u8>(out: &mut [f64], a: &[f64], b: &[f64], w: f64) -> usize {
    let n = out.len() / 8 * 8;
    let w = _mm512_set1_pd(w);
    for i in (0..n).step_by(8) {
        unsafe {
            let x = _mm512_loadu_pd(a.as_ptr().add(i));
            let y = _mm512_loadu_pd(b.as_ptr().add(i));
            let dst = out.as_mut_ptr().add(i);
            let z = match OP {
                ADD => _mm512_add_pd(x, y),
                SUB => _mm512_sub_pd(x, y),
                MUL => _mm512_mul_pd(x, y),
                SCALE => _mm512_mul_pd(w, x),
                AXPY => _mm512_add_pd(_mm512_loadu_pd(dst), _mm512_mul_pd(w, x)),
                ACC_MUL => _mm512_add_pd(_mm512_loadu_pd(dst), _mm512_mul_pd(x, y)),
                _ => unreachable!(),
            };
            _mm512_storeu_pd(dst, z);
        }
    }
    n
}

/// Classification uses the binary64 exponent, including all NaN payloads.
/// No floating comparison, arithmetic, or reduction-order change is involved.
#[inline]
pub(super) fn finite(backend: AdmittedBackend, xs: &[f64]) -> bool {
    let (ok, n) = match backend.get() {
        #[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
        SimdBackend::Avx512 if xs.len() >= 32 => unsafe { finite512(xs) },
        #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
        SimdBackend::Avx2 if xs.len() >= 16 => unsafe { finite256(xs) },
        _ => (true, 0),
    };
    ok && xs[n..].iter().all(|x| x.is_finite())
}
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
unsafe fn finite256(xs: &[f64]) -> (bool, usize) {
    let n = xs.len() / 4 * 4;
    let exponent = _mm256_set1_epi64x(0x7ff0000000000000);
    for i in (0..n).step_by(4) {
        let x = unsafe { _mm256_loadu_pd(xs.as_ptr().add(i)) };
        let masked = _mm256_and_si256(_mm256_castpd_si256(x), exponent);
        let bad = _mm256_cmpeq_epi64(masked, exponent);
        if _mm256_movemask_pd(_mm256_castsi256_pd(bad)) != 0 {
            return (false, n);
        }
    }
    (true, n)
}
#[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
#[clippy::msrv = "1.89"]
#[target_feature(enable = "avx512f")]
unsafe fn finite512(xs: &[f64]) -> (bool, usize) {
    let n = xs.len() / 8 * 8;
    let exponent = _mm512_set1_epi64(0x7ff0000000000000);
    for i in (0..n).step_by(8) {
        let x = unsafe { _mm512_loadu_pd(xs.as_ptr().add(i)) };
        let masked = _mm512_and_si512(_mm512_castpd_si512(x), exponent);
        if _mm512_cmpeq_epi64_mask(masked, exponent) != 0 {
            return (false, n);
        }
    }
    (true, n)
}

#[inline]
pub(super) fn apply32<const OP: u8>(
    backend: AdmittedBackend,
    out: &mut [f32],
    a: &[f32],
    b: &[f32],
    w: f32,
) {
    assert_eq!(out.len(), a.len());
    assert_eq!(out.len(), b.len());
    // Backend is admitted by Plan::workspace_with_backend or chosen by best().
    // Safety: the caller holds exclusive destination and shared source slices,
    // length checks precede vector loads, and only complete chunks are accessed.
    let n = match backend.get() {
        #[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
        SimdBackend::Avx512 if out.len() >= 64 => unsafe { avx512_32::<OP>(out, a, b, w) },
        #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
        SimdBackend::Avx2 if out.len() >= 32 => unsafe { avx2_32::<OP>(out, a, b, w) },
        _ => 0,
    };
    scalar::<OP, _>(&mut out[n..], &a[n..], &b[n..], w);
}
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
unsafe fn avx2_32<const OP: u8>(out: &mut [f32], a: &[f32], b: &[f32], w: f32) -> usize {
    let n = out.len() / 8 * 8;
    let w = _mm256_set1_ps(w);
    for i in (0..n).step_by(8) {
        // All eight lanes are within the checked slices, no alignment required.
        unsafe {
            let x = _mm256_loadu_ps(a.as_ptr().add(i));
            let y = _mm256_loadu_ps(b.as_ptr().add(i));
            let dst = out.as_mut_ptr().add(i);
            let z = match OP {
                ADD => _mm256_add_ps(x, y),
                SUB => _mm256_sub_ps(x, y),
                MUL => _mm256_mul_ps(x, y),
                SCALE => _mm256_mul_ps(w, x),
                AXPY => _mm256_add_ps(_mm256_loadu_ps(dst), _mm256_mul_ps(w, x)),
                ACC_MUL => _mm256_add_ps(_mm256_loadu_ps(dst), _mm256_mul_ps(x, y)),
                _ => unreachable!(),
            };
            _mm256_storeu_ps(dst, z);
        }
    }
    n
}
// AVX-512 intrinsics are stable starting in Rust 1.89. Keep the default
// build's 1.85 MSRV; this optional feature requires the newer compiler.
#[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
#[clippy::msrv = "1.89"]
#[target_feature(enable = "avx512f")]
unsafe fn avx512_32<const OP: u8>(out: &mut [f32], a: &[f32], b: &[f32], w: f32) -> usize {
    let n = out.len() / 16 * 16;
    let w = _mm512_set1_ps(w);
    for i in (0..n).step_by(16) {
        unsafe {
            let x = _mm512_loadu_ps(a.as_ptr().add(i));
            let y = _mm512_loadu_ps(b.as_ptr().add(i));
            let dst = out.as_mut_ptr().add(i);
            let z = match OP {
                ADD => _mm512_add_ps(x, y),
                SUB => _mm512_sub_ps(x, y),
                MUL => _mm512_mul_ps(x, y),
                SCALE => _mm512_mul_ps(w, x),
                AXPY => _mm512_add_ps(_mm512_loadu_ps(dst), _mm512_mul_ps(w, x)),
                ACC_MUL => _mm512_add_ps(_mm512_loadu_ps(dst), _mm512_mul_ps(x, y)),
                _ => unreachable!(),
            };
            _mm512_storeu_ps(dst, z);
        }
    }
    n
}

#[inline]
pub(super) fn finite32(backend: AdmittedBackend, xs: &[f32]) -> bool {
    let (ok, n) = match backend.get() {
        #[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
        SimdBackend::Avx512 if xs.len() >= 64 => unsafe { finite512_32(xs) },
        #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
        SimdBackend::Avx2 if xs.len() >= 32 => unsafe { finite256_32(xs) },
        _ => (true, 0),
    };
    ok && xs[n..].iter().all(|x| x.is_finite())
}
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
unsafe fn finite256_32(xs: &[f32]) -> (bool, usize) {
    let n = xs.len() / 8 * 8;
    let exponent = _mm256_set1_epi32(0x7f800000);
    for i in (0..n).step_by(8) {
        let x = unsafe { _mm256_loadu_ps(xs.as_ptr().add(i)) };
        let masked = _mm256_and_si256(_mm256_castps_si256(x), exponent);
        let bad = _mm256_cmpeq_epi32(masked, exponent);
        if _mm256_movemask_ps(_mm256_castsi256_ps(bad)) != 0 {
            return (false, n);
        }
    }
    (true, n)
}
#[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
#[clippy::msrv = "1.89"]
#[target_feature(enable = "avx512f")]
unsafe fn finite512_32(xs: &[f32]) -> (bool, usize) {
    let n = xs.len() / 16 * 16;
    let exponent = _mm512_set1_epi32(0x7f800000);
    for i in (0..n).step_by(16) {
        let x = unsafe { _mm512_loadu_ps(xs.as_ptr().add(i)) };
        let masked = _mm512_and_si512(_mm512_castps_si512(x), exponent);
        if _mm512_cmpeq_epi32_mask(masked, exponent) != 0 {
            return (false, n);
        }
    }
    (true, n)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn compare<const OP: u8>(backend: SimdBackend, n: usize) {
        let values = [
            0.,
            -0.,
            f64::from_bits(1),
            -f64::from_bits(1),
            f64::MIN_POSITIVE,
            -f64::MIN_POSITIVE,
            1.,
            -1.,
            2.,
            -3.,
            f64::MAX,
            -f64::MAX,
            0.125,
            -0.75,
        ];
        let mut a = vec![0.; n + 2];
        let mut b = a.clone();
        let mut init = a.clone();
        let mut seed = 12345678u64;
        for (i, ((a, b), d)) in a
            .iter_mut()
            .zip(b.iter_mut())
            .zip(init.iter_mut())
            .enumerate()
        {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let rnd = ((seed >> 32) as i32) as f64 / 2147483648.;
            *a = if i % 3 == 0 {
                rnd
            } else {
                values[i % values.len()]
            };
            *b = if i % 4 == 0 {
                -rnd
            } else {
                values[(i * 3 + 4) % values.len()]
            };
            *d = values[(i * 7 + 1) % values.len()];
        }
        for w in [0., -0., -0.125, f64::MAX] {
            let mut reference = init.clone();
            let mut actual = init.clone();
            scalar::<OP, _>(&mut reference[1..n + 1], &a[1..n + 1], &b[1..n + 1], w);
            apply::<OP>(
                AdmittedBackend::new(backend).unwrap(),
                &mut actual[1..n + 1],
                &a[1..n + 1],
                &b[1..n + 1],
                w,
            );
            for (i, (v, w)) in reference.iter().zip(actual).enumerate() {
                assert!(
                    v.to_bits() == w.to_bits() || (v.is_nan() && w.is_nan()),
                    "{backend:?} op {OP} n {n} i {i}: {v} != {w}"
                );
            }
        }
    }
    #[test]
    fn all_available_lanes_match_scalar_including_tails_and_unaligned_slices() {
        for backend in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512] {
            if !backend.available() {
                continue;
            }
            for n in [0, 1, 3, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 1025] {
                compare::<ADD>(backend, n);
                compare::<SUB>(backend, n);
                compare::<MUL>(backend, n);
                compare::<SCALE>(backend, n);
                compare::<AXPY>(backend, n);
                compare::<ACC_MUL>(backend, n);
            }
        }
    }
    #[test]
    fn finite_lanes_and_tail_reject_every_exceptional_exponent() {
        let mut x = vec![f64::from_bits(1); 69];
        for backend in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512] {
            if !backend.available() {
                continue;
            }
            assert!(finite(AdmittedBackend::new(backend).unwrap(), &x[1..68]));
            for i in 1..68 {
                for word in [
                    0x7ff0000000000000,
                    0xfff0000000000000,
                    0x7ff0000000000001,
                    0x7fffffffffffffff,
                    0xfff8000000000000,
                ] {
                    x[i] = f64::from_bits(word);
                    assert!(!finite(AdmittedBackend::new(backend).unwrap(), &x[1..68]));
                }
                x[i] = f64::MAX;
                assert!(finite(AdmittedBackend::new(backend).unwrap(), &x[1..68]));
            }
        }
    }
    #[test]
    fn binary32_exceptional_lanes_and_tails() {
        fn check<const OP: u8>(b: AdmittedBackend, n: usize) {
            let vals = [
                0.0f32,
                -0.0,
                f32::from_bits(1),
                -f32::from_bits(1),
                f32::MIN_POSITIVE,
                -f32::MIN_POSITIVE,
                f32::MAX,
                -f32::MAX,
                1.,
                -2.,
                0.125,
                f32::INFINITY,
                f32::NAN,
            ];
            let x = (0..n + 2).map(|i| vals[i % vals.len()]).collect::<Vec<_>>();
            let y = (0..n + 2)
                .map(|i| vals[(3 * i + 5) % vals.len()])
                .collect::<Vec<_>>();
            for w in [0., -0., 0.125, f32::MAX] {
                let mut a = y.clone();
                let mut c = a.clone();
                scalar::<OP, _>(&mut a[1..n + 1], &x[1..n + 1], &y[1..n + 1], w);
                apply32::<OP>(b, &mut c[1..n + 1], &x[1..n + 1], &y[1..n + 1], w);
                for (&v, &z) in a.iter().zip(&c) {
                    assert!(v.to_bits() == z.to_bits() || (v.is_nan() && z.is_nan()));
                }
            }
        }
        for backend in [SimdBackend::Scalar, SimdBackend::Avx2, SimdBackend::Avx512] {
            let Some(b) = AdmittedBackend::new(backend) else {
                continue;
            };
            for n in [0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 65, 257] {
                check::<ADD>(b, n);
                check::<SUB>(b, n);
                check::<MUL>(b, n);
                check::<SCALE>(b, n);
                check::<AXPY>(b, n);
                check::<ACC_MUL>(b, n);
            }
            let mut x = vec![f32::from_bits(1); 69];
            for i in 1..68 {
                for word in [0x7f800000, 0xff800000, 0x7f800001, 0x7fffffff, 0xffc00000] {
                    x[i] = f32::from_bits(word);
                    assert!(!finite32(b, &x[1..68]));
                }
                x[i] = f32::MAX;
                assert!(finite32(b, &x[1..68]));
            }
        }
    }
}
