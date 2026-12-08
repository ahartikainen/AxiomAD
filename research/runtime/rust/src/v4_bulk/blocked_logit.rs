//! Opt-in eight-row blocked design for active Bernoulli GLMs. Full blocks
//! are column-major, the short tail is row-major. No padding or extra
//! persistent numerical data. SIMD reductions reassociate observations.
use super::{bernoulli_lane, fixed_dot, row_axpy, AdmittedBackend, Jet, LogitKernel};
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
use super::{logit_simd, SimdBackend};
const BLOCK: usize = 8;

pub(super) fn supported(width: usize) -> bool {
    matches!(width, 1 | 2 | 3 | 4 | 8)
}

pub(super) fn pack<D: Copy>(matrix: &mut [D], width: usize) {
    debug_assert!(supported(width));
    if matrix.is_empty() {
        return;
    }
    let mut tmp = [matrix[0]; BLOCK * BLOCK];
    for block in matrix.chunks_exact_mut(BLOCK * width) {
        for i in 0..BLOCK {
            for j in 0..width {
                tmp[j * BLOCK + i] = block[i * width + j];
            }
        }
        block.copy_from_slice(&tmp[..BLOCK * width]);
    }
}

fn scalar_rows<const N: usize, T: Jet>(
    matrix: &[f64],
    y: &[f64],
    x: &[T; N],
    g: &mut [T; N],
    total: &mut T,
    begin: usize,
    end: usize,
) {
    let full = y.len() / BLOCK * BLOCK;
    for (i, &yi) in y.iter().enumerate().take(end).skip(begin) {
        let row: [f64; N] = if i < full {
            let start = i / BLOCK * BLOCK * N + i % BLOCK;
            std::array::from_fn(|j| matrix[start + j * BLOCK])
        } else {
            matrix[i * N..(i + 1) * N].try_into().unwrap()
        };
        let (v, w) = bernoulli_lane(fixed_dot(&row, x), yi);
        *total += v;
        row_axpy(g, &row, w);
    }
}

pub(super) fn evaluate<const N: usize, T: Jet>(
    backend: AdmittedBackend,
    kernel: LogitKernel,
    matrix: &[f64],
    y: &[f64],
    x: &[T],
    score: &mut [T],
) -> T {
    let x: &[T; N] = x.try_into().unwrap();
    debug_assert_eq!(matrix.len(), N * y.len());
    debug_assert_eq!(score.len(), N);
    if kernel == LogitKernel::ExperimentalPolynomial {
        match backend.get() {
            #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
            SimdBackend::Avx2 => return unsafe { avx2(matrix, y, x, score) },
            #[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
            SimdBackend::Avx512 => return unsafe { avx512(matrix, y, x, score) },
            _ => {}
        }
    }
    let mut g = [T::c(0.); N];
    let mut total = T::c(0.);
    scalar_rows(matrix, y, x, &mut g, &mut total, 0, y.len());
    score.copy_from_slice(&g);
    total
}

#[cfg(target_arch = "x86")]
use std::arch::x86::*;
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;

#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[target_feature(enable = "avx2")]
unsafe fn avx2<const N: usize, T: Jet>(
    matrix: &[f64],
    y: &[f64],
    x: &[T; N],
    score: &mut [T],
) -> T {
    const L: usize = 4;
    let zero = _mm256_setzero_pd();
    let one = _mm256_set1_pd(1.);
    let two = _mm256_set1_pd(2.);
    let bound = _mm256_set1_pd(512.);
    let finite = _mm256_set1_pd(f64::MAX);
    let beta: [__m256d; N] = x.map(|v| _mm256_set1_pd(v.value()));
    let direction: [__m256d; N] = x.map(|v| _mm256_set1_pd(v.tangent()));
    let (mut values, mut value_d) = (zero, zero);
    let (mut gradients, mut products) = ([zero; N], [zero; N]);
    let mut g = [T::c(0.); N];
    let mut total = T::c(0.);
    let full = y.len() / BLOCK * BLOCK;
    for i in (0..full).step_by(L) {
        let start = i / BLOCK * BLOCK * N + i % BLOCK;
        // SAFETY: complete blocks only; each column contains BLOCK elements.
        let columns: [__m256d; N] = std::array::from_fn(|j| unsafe {
            _mm256_loadu_pd(matrix.as_ptr().add(start + j * BLOCK))
        });
        let mut eta = zero;
        let mut eta_d = zero;
        for j in 0..N {
            eta = _mm256_add_pd(eta, _mm256_mul_pd(columns[j], beta[j]));
            if T::DIRECTIONAL {
                eta_d = _mm256_add_pd(eta_d, _mm256_mul_pd(columns[j], direction[j]));
            }
        }
        let a = _mm256_max_pd(eta, _mm256_sub_pd(zero, eta));
        let abs_d = _mm256_max_pd(eta_d, _mm256_sub_pd(zero, eta_d));
        if !(_mm256_movemask_pd(_mm256_cmp_pd::<_CMP_LE_OQ>(a, bound)) == 15)
            || (T::DIRECTIONAL
                && !(_mm256_movemask_pd(_mm256_cmp_pd::<_CMP_LE_OQ>(abs_d, finite)) == 15))
        {
            scalar_rows(matrix, y, x, &mut g, &mut total, i, i + L);
            continue;
        }
        let (q, log, inv) = logit_simd::packet256(a);
        // Labels have already been validated as 0 or 1. Both branches use
        // the small score directly; no cancellation from 1 - sigmoid.
        let labels = unsafe { _mm256_loadu_pd(y.as_ptr().add(i)) };
        let sign = _mm256_sub_pd(_mm256_mul_pd(two, labels), one);
        let margin = _mm256_mul_pd(sign, eta);
        let positive = _mm256_cmp_pd::<_CMP_GE_OQ>(margin, zero);
        let small = _mm256_mul_pd(q, inv);
        let v = _mm256_blendv_pd(
            _mm256_sub_pd(margin, log),
            _mm256_sub_pd(zero, log),
            positive,
        );
        let w = _mm256_mul_pd(sign, _mm256_blendv_pd(inv, small, positive));
        values = _mm256_add_pd(values, v);
        for j in 0..N {
            gradients[j] = _mm256_add_pd(gradients[j], _mm256_mul_pd(w, columns[j]));
        }
        if T::DIRECTIONAL {
            value_d = _mm256_add_pd(value_d, _mm256_mul_pd(w, eta_d));
            let dw = _mm256_mul_pd(_mm256_sub_pd(zero, _mm256_mul_pd(small, inv)), eta_d);
            for j in 0..N {
                products[j] = _mm256_add_pd(products[j], _mm256_mul_pd(dw, columns[j]));
            }
        }
    }
    // Fixed lane-order reduction, followed by the row-major short tail.
    let reduce = |v: __m256d| {
        let mut lanes = [0.; L];
        unsafe { _mm256_storeu_pd(lanes.as_mut_ptr(), v) };
        lanes.into_iter().fold(0., |a, b| a + b)
    };
    total += T::input(reduce(values), reduce(value_d));
    for j in 0..N {
        g[j] += T::input(reduce(gradients[j]), reduce(products[j]));
    }
    scalar_rows(matrix, y, x, &mut g, &mut total, full, y.len());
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
    let zero = _mm512_setzero_pd();
    let one = _mm512_set1_pd(1.);
    let two = _mm512_set1_pd(2.);
    let bound = _mm512_set1_pd(512.);
    let finite = _mm512_set1_pd(f64::MAX);
    let beta: [__m512d; N] = x.map(|v| _mm512_set1_pd(v.value()));
    let direction: [__m512d; N] = x.map(|v| _mm512_set1_pd(v.tangent()));
    let (mut values, mut value_d) = (zero, zero);
    let (mut gradients, mut products) = ([zero; N], [zero; N]);
    let mut g = [T::c(0.); N];
    let mut total = T::c(0.);
    let full = y.len() / BLOCK * BLOCK;
    for i in (0..full).step_by(L) {
        let start = i / BLOCK * BLOCK * N + i % BLOCK;
        // SAFETY: complete blocks only; each column contains BLOCK elements.
        let columns: [__m512d; N] = std::array::from_fn(|j| unsafe {
            _mm512_loadu_pd(matrix.as_ptr().add(start + j * BLOCK))
        });
        let mut eta = zero;
        let mut eta_d = zero;
        for j in 0..N {
            eta = _mm512_add_pd(eta, _mm512_mul_pd(columns[j], beta[j]));
            if T::DIRECTIONAL {
                eta_d = _mm512_add_pd(eta_d, _mm512_mul_pd(columns[j], direction[j]));
            }
        }
        let a = _mm512_max_pd(eta, _mm512_sub_pd(zero, eta));
        let abs_d = _mm512_max_pd(eta_d, _mm512_sub_pd(zero, eta_d));
        if !(_mm512_cmp_pd_mask::<_CMP_LE_OQ>(a, bound) == 255)
            || (T::DIRECTIONAL && !(_mm512_cmp_pd_mask::<_CMP_LE_OQ>(abs_d, finite) == 255))
        {
            scalar_rows(matrix, y, x, &mut g, &mut total, i, i + L);
            continue;
        }
        let (q, log, inv) = logit_simd::packet512(a);
        // Labels have already been validated as 0 or 1. Both branches use
        // the small score directly; no cancellation from 1 - sigmoid.
        let labels = unsafe { _mm512_loadu_pd(y.as_ptr().add(i)) };
        let sign = _mm512_sub_pd(_mm512_mul_pd(two, labels), one);
        let margin = _mm512_mul_pd(sign, eta);
        let positive = _mm512_cmp_pd_mask::<_CMP_GE_OQ>(margin, zero);
        let small = _mm512_mul_pd(q, inv);
        let v = _mm512_mask_blend_pd(
            positive,
            _mm512_sub_pd(margin, log),
            _mm512_sub_pd(zero, log),
        );
        let w = _mm512_mul_pd(sign, _mm512_mask_blend_pd(positive, inv, small));
        values = _mm512_add_pd(values, v);
        for j in 0..N {
            gradients[j] = _mm512_add_pd(gradients[j], _mm512_mul_pd(w, columns[j]));
        }
        if T::DIRECTIONAL {
            value_d = _mm512_add_pd(value_d, _mm512_mul_pd(w, eta_d));
            let dw = _mm512_mul_pd(_mm512_sub_pd(zero, _mm512_mul_pd(small, inv)), eta_d);
            for j in 0..N {
                products[j] = _mm512_add_pd(products[j], _mm512_mul_pd(dw, columns[j]));
            }
        }
    }
    // Fixed lane-order reduction, followed by the row-major short tail.
    let reduce = |v: __m512d| {
        let mut lanes = [0.; L];
        unsafe { _mm512_storeu_pd(lanes.as_mut_ptr(), v) };
        lanes.into_iter().fold(0., |a, b| a + b)
    };
    total += T::input(reduce(values), reduce(value_d));
    for j in 0..N {
        g[j] += T::input(reduce(gradients[j]), reduce(products[j]));
    }
    scalar_rows(matrix, y, x, &mut g, &mut total, full, y.len());
    score.copy_from_slice(&g);
    total
}
