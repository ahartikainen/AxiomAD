//! Packed normal/Poisson likelihoods. Fixed eight-row column blocks, no
//! second data copy. SIMD changes the observation reduction order. Poisson
//! deliberately keeps scalar exp, so no new transcendental approximation.
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
use super::SimdBackend;
use super::{fixed_dot, glm_lane, row_axpy, AdmittedBackend, Family, Jet};
const BLOCK: usize = 8;
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Model {
    FixedNormal,
    LogScaleNormal,
    Poisson,
}
#[allow(clippy::too_many_arguments)]
fn scalar_rows<const N: usize, T: Jet>(
    model: Model,
    matrix: &[f64],
    y: &[f64],
    x: &[T; N],
    scale: T,
    inv: T,
    g: &mut [T; N],
    gs: &mut T,
    total: &mut T,
    begin: usize,
) {
    let full = y.len() / BLOCK * BLOCK;
    for (i, &yi) in y.iter().enumerate().skip(begin) {
        let row: [f64; N] = if i < full {
            let start = i / BLOCK * BLOCK * N + i % BLOCK;
            std::array::from_fn(|j| matrix[start + j * BLOCK])
        } else {
            matrix[i * N..(i + 1) * N].try_into().unwrap()
        };
        let eta = fixed_dot(&row, x);
        let (v, w, s) = match model {
            Model::FixedNormal => {
                let r = eta - T::c(yi);
                (r * r, -r, T::c(0.))
            }
            Model::LogScaleNormal => glm_lane(Family::NormalLogScale, eta, yi, scale, inv),
            Model::Poisson => glm_lane(Family::PoissonLog, eta, yi, scale, inv),
        };
        *total += v;
        *gs += s;
        row_axpy(g, &row, w);
    }
}
#[allow(clippy::too_many_arguments)]
pub(super) fn evaluate<const N: usize, T: Jet>(
    backend: AdmittedBackend,
    model: Model,
    matrix: &[f64],
    y: &[f64],
    x: &[T],
    scale: T,
    inv: T,
    score: &mut [T],
) -> T {
    let x: &[T; N] = x.try_into().unwrap();
    debug_assert_eq!(matrix.len(), N * y.len());
    debug_assert_eq!(score.len(), N + usize::from(model == Model::LogScaleNormal));
    match backend.get() {
        #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
        SimdBackend::Avx2 => return unsafe { avx2(model, matrix, y, x, scale, inv, score) },
        #[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
        SimdBackend::Avx512 => return unsafe { avx512(model, matrix, y, x, scale, inv, score) },
        _ => {}
    }
    let (mut g, mut gs, mut total) = ([T::c(0.); N], T::c(0.), T::c(0.));
    scalar_rows(
        model, matrix, y, x, scale, inv, &mut g, &mut gs, &mut total, 0,
    );
    score[..N].copy_from_slice(&g);
    if model == Model::LogScaleNormal {
        score[N] = gs;
    }
    total
}
#[cfg(target_arch = "x86")]
use std::arch::x86::*;
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;
#[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
#[allow(clippy::too_many_arguments)]
#[target_feature(enable = "avx2")]
unsafe fn avx2<const N: usize, T: Jet>(
    model: Model,
    matrix: &[f64],
    y: &[f64],
    x: &[T; N],
    scale: T,
    inv: T,
    score: &mut [T],
) -> T {
    const L: usize = 4;
    let zero = _mm256_setzero_pd();
    let one = _mm256_set1_pd(1.);
    let half = _mm256_set1_pd(-0.5);
    let invv = _mm256_set1_pd(inv.value());
    let invd = _mm256_set1_pd(inv.tangent());
    let sv = _mm256_set1_pd(scale.value());
    let sd = _mm256_set1_pd(scale.tangent());
    let beta: [__m256d; N] = x.map(|v| _mm256_set1_pd(v.value()));
    let direction: [__m256d; N] = x.map(|v| _mm256_set1_pd(v.tangent()));
    let (mut value, mut value_d, mut scale_g, mut scale_h) = (zero, zero, zero, zero);
    let (mut gradient, mut product) = ([zero; N], [zero; N]);
    let full = y.len() / BLOCK * BLOCK;
    for i in (0..full).step_by(L) {
        let start = i / BLOCK * BLOCK * N + i % BLOCK;
        // Complete packets only, with validated dimensions. Unaligned loads.
        let cols: [__m256d; N] = std::array::from_fn(|j| unsafe {
            _mm256_loadu_pd(matrix.as_ptr().add(start + j * BLOCK))
        });
        let (mut eta, mut ed) = (zero, zero);
        for j in 0..N {
            eta = _mm256_add_pd(eta, _mm256_mul_pd(cols[j], beta[j]));
            if T::DIRECTIONAL {
                ed = _mm256_add_pd(ed, _mm256_mul_pd(cols[j], direction[j]));
            }
        }
        let obs = unsafe { _mm256_loadu_pd(y.as_ptr().add(i)) };
        let (v, w, s, dv, dw, ds) = match model {
            Model::FixedNormal => {
                let r = _mm256_sub_pd(eta, obs);
                let vv = _mm256_mul_pd(r, r);
                let dd = if T::DIRECTIONAL {
                    _mm256_add_pd(_mm256_mul_pd(ed, r), _mm256_mul_pd(r, ed))
                } else {
                    zero
                };
                (
                    vv,
                    _mm256_sub_pd(zero, r),
                    zero,
                    dd,
                    _mm256_sub_pd(zero, ed),
                    zero,
                )
            }
            Model::LogScaleNormal => {
                let r = _mm256_sub_pd(eta, obs);
                let z = _mm256_mul_pd(r, invv);
                let square = _mm256_mul_pd(z, z);
                let v = _mm256_sub_pd(_mm256_mul_pd(half, square), sv);
                let nz = _mm256_sub_pd(zero, z);
                let w = _mm256_mul_pd(nz, invv);
                let s = _mm256_sub_pd(square, one);
                if T::DIRECTIONAL {
                    let zd = _mm256_add_pd(_mm256_mul_pd(ed, invv), _mm256_mul_pd(r, invd));
                    let ds = _mm256_add_pd(_mm256_mul_pd(zd, z), _mm256_mul_pd(z, zd));
                    let dv = _mm256_sub_pd(_mm256_mul_pd(half, ds), sd);
                    let dw = _mm256_add_pd(
                        _mm256_mul_pd(_mm256_sub_pd(zero, zd), invv),
                        _mm256_mul_pd(nz, invd),
                    );
                    (v, w, s, dv, dw, ds)
                } else {
                    (v, w, s, zero, zero, zero)
                }
            }
            Model::Poisson => {
                // The scalar library exponential is unchanged. Check every
                // predictor before evaluating it, including derivative inputs.
                let mut z = [0.; L];
                unsafe { _mm256_storeu_pd(z.as_mut_ptr(), eta) };
                if z.iter().any(|v| !v.is_finite()) {
                    return T::c(f64::NAN);
                }
                let rates = z.map(f64::exp);
                let rate = unsafe { _mm256_loadu_pd(rates.as_ptr()) };
                let v = _mm256_sub_pd(_mm256_mul_pd(obs, eta), rate);
                let w = _mm256_sub_pd(obs, rate);
                if T::DIRECTIONAL {
                    let dr = _mm256_mul_pd(rate, ed);
                    (
                        v,
                        w,
                        zero,
                        _mm256_sub_pd(_mm256_mul_pd(obs, ed), dr),
                        _mm256_sub_pd(zero, dr),
                        zero,
                    )
                } else {
                    (v, w, zero, zero, zero, zero)
                }
            }
        };
        value = _mm256_add_pd(value, v);
        scale_g = _mm256_add_pd(scale_g, s);
        for j in 0..N {
            gradient[j] = _mm256_add_pd(gradient[j], _mm256_mul_pd(w, cols[j]));
        }
        if T::DIRECTIONAL {
            value_d = _mm256_add_pd(value_d, dv);
            scale_h = _mm256_add_pd(scale_h, ds);
            for j in 0..N {
                product[j] = _mm256_add_pd(product[j], _mm256_mul_pd(dw, cols[j]));
            }
        }
    }
    let reduce = |v: __m256d| {
        let mut lanes = [0.; L];
        unsafe { _mm256_storeu_pd(lanes.as_mut_ptr(), v) };
        lanes.into_iter().fold(0., |a, b| a + b)
    };
    let mut total = T::input(reduce(value), reduce(value_d));
    let mut g: [T; N] = std::array::from_fn(|j| T::input(reduce(gradient[j]), reduce(product[j])));
    let mut gs = T::input(reduce(scale_g), reduce(scale_h));
    scalar_rows(
        model, matrix, y, x, scale, inv, &mut g, &mut gs, &mut total, full,
    );
    score[..N].copy_from_slice(&g);
    if model == Model::LogScaleNormal {
        score[N] = gs;
    }
    total
}
#[cfg(all(feature = "avx512", any(target_arch = "x86", target_arch = "x86_64")))]
#[clippy::msrv = "1.89"]
#[allow(clippy::too_many_arguments)]
#[target_feature(enable = "avx512f")]
unsafe fn avx512<const N: usize, T: Jet>(
    model: Model,
    matrix: &[f64],
    y: &[f64],
    x: &[T; N],
    scale: T,
    inv: T,
    score: &mut [T],
) -> T {
    const L: usize = 8;
    let zero = _mm512_setzero_pd();
    let one = _mm512_set1_pd(1.);
    let half = _mm512_set1_pd(-0.5);
    let invv = _mm512_set1_pd(inv.value());
    let invd = _mm512_set1_pd(inv.tangent());
    let sv = _mm512_set1_pd(scale.value());
    let sd = _mm512_set1_pd(scale.tangent());
    let beta: [__m512d; N] = x.map(|v| _mm512_set1_pd(v.value()));
    let direction: [__m512d; N] = x.map(|v| _mm512_set1_pd(v.tangent()));
    let (mut value, mut value_d, mut scale_g, mut scale_h) = (zero, zero, zero, zero);
    let (mut gradient, mut product) = ([zero; N], [zero; N]);
    let full = y.len() / BLOCK * BLOCK;
    for i in (0..full).step_by(L) {
        let start = i / BLOCK * BLOCK * N + i % BLOCK;
        // Complete packets only, with validated dimensions. Unaligned loads.
        let cols: [__m512d; N] = std::array::from_fn(|j| unsafe {
            _mm512_loadu_pd(matrix.as_ptr().add(start + j * BLOCK))
        });
        let (mut eta, mut ed) = (zero, zero);
        for j in 0..N {
            eta = _mm512_add_pd(eta, _mm512_mul_pd(cols[j], beta[j]));
            if T::DIRECTIONAL {
                ed = _mm512_add_pd(ed, _mm512_mul_pd(cols[j], direction[j]));
            }
        }
        let obs = unsafe { _mm512_loadu_pd(y.as_ptr().add(i)) };
        let (v, w, s, dv, dw, ds) = match model {
            Model::FixedNormal => {
                let r = _mm512_sub_pd(eta, obs);
                let vv = _mm512_mul_pd(r, r);
                let dd = if T::DIRECTIONAL {
                    _mm512_add_pd(_mm512_mul_pd(ed, r), _mm512_mul_pd(r, ed))
                } else {
                    zero
                };
                (
                    vv,
                    _mm512_sub_pd(zero, r),
                    zero,
                    dd,
                    _mm512_sub_pd(zero, ed),
                    zero,
                )
            }
            Model::LogScaleNormal => {
                let r = _mm512_sub_pd(eta, obs);
                let z = _mm512_mul_pd(r, invv);
                let square = _mm512_mul_pd(z, z);
                let v = _mm512_sub_pd(_mm512_mul_pd(half, square), sv);
                let nz = _mm512_sub_pd(zero, z);
                let w = _mm512_mul_pd(nz, invv);
                let s = _mm512_sub_pd(square, one);
                if T::DIRECTIONAL {
                    let zd = _mm512_add_pd(_mm512_mul_pd(ed, invv), _mm512_mul_pd(r, invd));
                    let ds = _mm512_add_pd(_mm512_mul_pd(zd, z), _mm512_mul_pd(z, zd));
                    let dv = _mm512_sub_pd(_mm512_mul_pd(half, ds), sd);
                    let dw = _mm512_add_pd(
                        _mm512_mul_pd(_mm512_sub_pd(zero, zd), invv),
                        _mm512_mul_pd(nz, invd),
                    );
                    (v, w, s, dv, dw, ds)
                } else {
                    (v, w, s, zero, zero, zero)
                }
            }
            Model::Poisson => {
                // The scalar library exponential is unchanged. Check every
                // predictor before evaluating it, including derivative inputs.
                let mut z = [0.; L];
                unsafe { _mm512_storeu_pd(z.as_mut_ptr(), eta) };
                if z.iter().any(|v| !v.is_finite()) {
                    return T::c(f64::NAN);
                }
                let rates = z.map(f64::exp);
                let rate = unsafe { _mm512_loadu_pd(rates.as_ptr()) };
                let v = _mm512_sub_pd(_mm512_mul_pd(obs, eta), rate);
                let w = _mm512_sub_pd(obs, rate);
                if T::DIRECTIONAL {
                    let dr = _mm512_mul_pd(rate, ed);
                    (
                        v,
                        w,
                        zero,
                        _mm512_sub_pd(_mm512_mul_pd(obs, ed), dr),
                        _mm512_sub_pd(zero, dr),
                        zero,
                    )
                } else {
                    (v, w, zero, zero, zero, zero)
                }
            }
        };
        value = _mm512_add_pd(value, v);
        scale_g = _mm512_add_pd(scale_g, s);
        for j in 0..N {
            gradient[j] = _mm512_add_pd(gradient[j], _mm512_mul_pd(w, cols[j]));
        }
        if T::DIRECTIONAL {
            value_d = _mm512_add_pd(value_d, dv);
            scale_h = _mm512_add_pd(scale_h, ds);
            for j in 0..N {
                product[j] = _mm512_add_pd(product[j], _mm512_mul_pd(dw, cols[j]));
            }
        }
    }
    let reduce = |v: __m512d| {
        let mut lanes = [0.; L];
        unsafe { _mm512_storeu_pd(lanes.as_mut_ptr(), v) };
        lanes.into_iter().fold(0., |a, b| a + b)
    };
    let mut total = T::input(reduce(value), reduce(value_d));
    let mut g: [T; N] = std::array::from_fn(|j| T::input(reduce(gradient[j]), reduce(product[j])));
    let mut gs = T::input(reduce(scale_g), reduce(scale_h));
    scalar_rows(
        model, matrix, y, x, scale, inv, &mut g, &mut gs, &mut total, full,
    );
    score[..N].copy_from_slice(&g);
    if model == Model::LogScaleNormal {
        score[N] = gs;
    }
    total
}
