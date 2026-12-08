//! Opt-in experimental polynomial Bernoulli provider. The scalar libm
//! kernel remains the default. Exact-series truncation and sampled machine
//! error are distinct contracts: no universal machine error bound is claimed.
//! All lanes must have finite predictors and |eta| <= 512; otherwise the
//! entire block uses the original stable scalar kernel. No target clipping.
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
use super::{bernoulli_lane, fixed_dot, row_axpy, SimdBackend};
use super::{AdmittedBackend, Jet};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum LogitKernel {
    #[default]
    Reference,
    ExperimentalPolynomial,
}

// ln(2) split into a high part with trailing zero bits and a low correction.
// This limits cancellation in range reduction. k <= 739 in the admitted
// interval, so multiplying k by HI is exact in binary64.
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
const HI: f64 = 0.6931471803691238;
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
const LO: f64 = 1.9082149292705877e-10;
#[cfg(target_arch = "x86")]
use std::arch::x86::*;
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

// Horner coefficients for the 13th-degree exponential polynomial. The
// mathematical log polynomial is 2*t*(1+t^2/3+...+t^30/31), where t=q/(2+q).
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
const EXP: [f64; 14] = [
    1.0,
    1.0,
    0.5,
    0.16666666666666666,
    0.041666666666666664,
    0.008333333333333333,
    0.001388888888888889,
    0.0001984126984126984,
    2.48015873015873e-05,
    2.7557319223985893e-06,
    2.755731922398589e-07,
    2.505210838544172e-08,
    2.08767569878681e-09,
    1.6059043836821613e-10,
];
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
const LOG: [f64; 16] = [
    1.0,
    0.3333333333333333,
    0.2,
    0.14285714285714285,
    0.1111111111111111,
    0.09090909090909091,
    0.07692307692307693,
    0.06666666666666667,
    0.058823529411764705,
    0.05263157894736842,
    0.047619047619047616,
    0.043478260869565216,
    0.04,
    0.037037037037037035,
    0.034482758620689655,
    0.03225806451612903,
];

// All complete lanes are checked before calling packet arithmetic. f64
// and Dual share the same approximate value, score and analytic curvature.
// The latter are approximations to the original mathematical derivatives,
// NOT derivatives of the rounded polynomial program.
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[inline]
fn lane<T: Jet>(eta: T, y: f64, q: f64, l: f64, inv: f64) -> (T, T) {
    let sign = if y == 1. { 1. } else { -1. };
    let margin = sign * eta.value();
    let small = q * inv;
    let (v, s) = if margin >= 0. {
        (-l, small)
    } else {
        (margin - l, inv)
    };
    let s = sign * s;
    let c = -small * inv;
    (
        T::input(v, s * eta.tangent()),
        T::input(s, c * eta.tangent()),
    )
}

// The hot loops run inside target-feature functions. Scalar row reductions
// and gradient additions retain the reference's observation order; only the
// exp/log1p/reciprocal calculation is changed for admitted complete packets.
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
unsafe fn avx2<const N: usize, T: Jet>(
    matrix: &[f64],
    y: &[f64],
    x: &[T; N],
    score: &mut [T],
) -> T {
    const L: usize = 4;
    let mut total = T::c(0.);
    let mut g = [T::c(0.); N];
    let n = y.len() / L * L;
    for i in (0..n).step_by(L) {
        let block = &matrix[i * N..(i + L) * N];
        let eta: [T; L] =
            std::array::from_fn(|j| fixed_dot(block[j * N..(j + 1) * N].try_into().unwrap(), x));
        // Bound both the conversion to i32 and exponent construction, and
        // preserve the reference rejection behaviour for nonfinite jets.
        if eta.iter().all(|v| v.finite() && v.value().abs() <= 512.) {
            let a = eta.map(|v| v.value().abs());
            // SAFETY: a and every destination contain exactly L doubles.
            let a = unsafe { _mm256_loadu_pd(a.as_ptr()) };
            let (q, l, inv) = packet256(a);
            let (mut qs, mut ls, mut invs) = ([0.; L], [0.; L], [0.; L]);
            unsafe {
                _mm256_storeu_pd(qs.as_mut_ptr(), q);
                _mm256_storeu_pd(ls.as_mut_ptr(), l);
                _mm256_storeu_pd(invs.as_mut_ptr(), inv);
            }
            for j in 0..L {
                let (v, w) = lane(eta[j], y[i + j], qs[j], ls[j], invs[j]);
                total += v;
                row_axpy(&mut g, &block[j * N..(j + 1) * N], w);
            }
        } else {
            for j in 0..L {
                let (v, w) = bernoulli_lane(eta[j], y[i + j]);
                total += v;
                row_axpy(&mut g, &block[j * N..(j + 1) * N], w);
            }
        }
    }
    for (j, &yi) in y[n..].iter().enumerate() {
        let row: &[f64; N] = matrix[(n + j) * N..(n + j + 1) * N].try_into().unwrap();
        let (v, w) = bernoulli_lane(fixed_dot(row, x), yi);
        total += v;
        row_axpy(&mut g, row, w);
    }
    score.copy_from_slice(&g);
    total
}

#[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
#[clippy::msrv = "1.89"]
#[target_feature(enable = "avx512f")]
unsafe fn avx512<const N: usize, T: Jet>(
    matrix: &[f64],
    y: &[f64],
    x: &[T; N],
    score: &mut [T],
) -> T {
    const L: usize = 8;
    let mut total = T::c(0.);
    let mut g = [T::c(0.); N];
    let n = y.len() / L * L;
    for i in (0..n).step_by(L) {
        let block = &matrix[i * N..(i + L) * N];
        let eta: [T; L] =
            std::array::from_fn(|j| fixed_dot(block[j * N..(j + 1) * N].try_into().unwrap(), x));
        // Bound both the conversion to i32 and exponent construction, and
        // preserve the reference rejection behaviour for nonfinite jets.
        if eta.iter().all(|v| v.finite() && v.value().abs() <= 512.) {
            let a = eta.map(|v| v.value().abs());
            // SAFETY: a and every destination contain exactly L doubles.
            let a = unsafe { _mm512_loadu_pd(a.as_ptr()) };
            let (q, l, inv) = packet512(a);
            let (mut qs, mut ls, mut invs) = ([0.; L], [0.; L], [0.; L]);
            unsafe {
                _mm512_storeu_pd(qs.as_mut_ptr(), q);
                _mm512_storeu_pd(ls.as_mut_ptr(), l);
                _mm512_storeu_pd(invs.as_mut_ptr(), inv);
            }
            for j in 0..L {
                let (v, w) = lane(eta[j], y[i + j], qs[j], ls[j], invs[j]);
                total += v;
                row_axpy(&mut g, &block[j * N..(j + 1) * N], w);
            }
        } else {
            for j in 0..L {
                let (v, w) = bernoulli_lane(eta[j], y[i + j]);
                total += v;
                row_axpy(&mut g, &block[j * N..(j + 1) * N], w);
            }
        }
    }
    for (j, &yi) in y[n..].iter().enumerate() {
        let row: &[f64; N] = matrix[(n + j) * N..(n + j + 1) * N].try_into().unwrap();
        let (v, w) = bernoulli_lane(fixed_dot(row, x), yi);
        total += v;
        row_axpy(&mut g, row, w);
    }
    score.copy_from_slice(&g);
    total
}

pub(super) fn evaluate<const N: usize, T: Jet>(
    backend: AdmittedBackend,
    matrix: &[f64],
    y: &[f64],
    x: &[T],
    score: &mut [T],
) -> Option<T> {
    let x: &[T; N] = x.try_into().ok()?;
    // The feature token and previously admitted graph guarantee feature and
    // shape safety. Score width is exactly N for an active Bernoulli op.
    debug_assert_eq!(matrix.len(), N * y.len());
    debug_assert_eq!(score.len(), N);
    match backend.get() {
        #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
        SimdBackend::Avx2 => Some(unsafe { avx2(matrix, y, x, score) }),
        #[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
        SimdBackend::Avx512 => Some(unsafe { avx512(matrix, y, x, score) }),
        _ => {
            let _ = (matrix, y, x, score);
            None
        }
    }
}

#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
pub(super) fn packet256(a: __m256d) -> (__m256d, __m256d, __m256d) {
    let one = _mm256_set1_pd(1.);
    let two = _mm256_set1_pd(2.);
    let half = _mm256_set1_pd(0.5);
    let log2e = _mm256_set1_pd(std::f64::consts::LOG2_E);
    let hi = _mm256_set1_pd(HI);
    let lo = _mm256_set1_pd(LO);
    let ki = _mm256_cvttpd_epi32(_mm256_add_pd(_mm256_mul_pd(a, log2e), half));
    let k = _mm256_cvtepi32_pd(ki);
    let r = _mm256_add_pd(_mm256_sub_pd(_mm256_mul_pd(k, hi), a), _mm256_mul_pd(k, lo));
    let mut p = _mm256_set1_pd(EXP[13]);
    for &c in EXP[..13].iter().rev() {
        p = _mm256_add_pd(_mm256_mul_pd(p, r), _mm256_set1_pd(c));
    }
    // 2^(-k) is normal for every admitted exponent.
    let scale = _mm256_castsi256_pd(_mm256_slli_epi64::<52>(_mm256_sub_epi64(
        _mm256_set1_epi64x(1023),
        _mm256_cvtepi32_epi64(ki),
    )));
    let q = _mm256_mul_pd(p, scale);
    let inv = _mm256_div_pd(one, _mm256_add_pd(one, q));
    let t = _mm256_div_pd(q, _mm256_add_pd(two, q));
    let tt = _mm256_mul_pd(t, t);
    let mut p = _mm256_set1_pd(LOG[15]);
    for &c in LOG[..15].iter().rev() {
        p = _mm256_add_pd(_mm256_mul_pd(p, tt), _mm256_set1_pd(c));
    }
    let l = _mm256_mul_pd(_mm256_mul_pd(two, t), p);
    (q, l, inv)
}

#[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
#[clippy::msrv = "1.89"]
#[target_feature(enable = "avx512f")]
pub(super) fn packet512(a: __m512d) -> (__m512d, __m512d, __m512d) {
    let one = _mm512_set1_pd(1.);
    let two = _mm512_set1_pd(2.);
    let half = _mm512_set1_pd(0.5);
    let log2e = _mm512_set1_pd(std::f64::consts::LOG2_E);
    let hi = _mm512_set1_pd(HI);
    let lo = _mm512_set1_pd(LO);
    let ki = _mm512_cvttpd_epi32(_mm512_add_pd(_mm512_mul_pd(a, log2e), half));
    let k = _mm512_cvtepi32_pd(ki);
    let r = _mm512_add_pd(_mm512_sub_pd(_mm512_mul_pd(k, hi), a), _mm512_mul_pd(k, lo));
    let mut p = _mm512_set1_pd(EXP[13]);
    for &c in EXP[..13].iter().rev() {
        p = _mm512_add_pd(_mm512_mul_pd(p, r), _mm512_set1_pd(c));
    }
    // 2^(-k) is normal for every admitted exponent.
    let scale = _mm512_castsi512_pd(_mm512_slli_epi64::<52>(_mm512_sub_epi64(
        _mm512_set1_epi64(1023),
        _mm512_cvtepi32_epi64(ki),
    )));
    let q = _mm512_mul_pd(p, scale);
    let inv = _mm512_div_pd(one, _mm512_add_pd(one, q));
    let t = _mm512_div_pd(q, _mm512_add_pd(two, q));
    let tt = _mm512_mul_pd(t, t);
    let mut p = _mm512_set1_pd(LOG[15]);
    for &c in LOG[..15].iter().rev() {
        p = _mm512_add_pd(_mm512_mul_pd(p, tt), _mm512_set1_pd(c));
    }
    let l = _mm512_mul_pd(_mm512_mul_pd(two, t), p);
    (q, l, inv)
}

#[cfg(all(test, any(target_arch = "x86", target_arch = "x86_64")))]
mod coefficient_tests {
    use super::*;
    #[test]
    fn audited_binary64_words() {
        assert_eq!(
            EXP.map(f64::to_bits),
            [
                4607182418800017408,
                4607182418800017408,
                4602678819172646912,
                4595172819793696085,
                4586165620538955093,
                4575957461383581969,
                4564047942368979991,
                4551452160554016794,
                4537941361671905306,
                4523617214285662004,
                4508805057796939612,
                4493156764026750180,
                4477122120089393304,
                4460272573143870729
            ]
        );
        assert_eq!(
            LOG.map(f64::to_bits),
            [
                4607182418800017408,
                4599676419421066581,
                4596373779694328218,
                4594314991293244562,
                4592670820000712476,
                4591215111030249286,
                4590207312512236308,
                4589468260265693457,
                4588638185040256542,
                4587745830934523688,
                4587023449039406616,
                4586426698778222948,
                4585925428558828667,
                4585498420594159464,
                4585130310279789462,
                4584809698070499460
            ]
        );
        assert_eq!(
            [
                HI.to_bits(),
                LO.to_bits(),
                std::f64::consts::LOG2_E.to_bits()
            ],
            [
                4604418534311723008,
                4461442080421002358,
                4609176140021203710
            ]
        );
    }
}
