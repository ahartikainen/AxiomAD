//! Packed AVX2 binary32 likelihood arithmetic with local binary64 reductions.
//! Complete eight-row packets, scalar tail, no persistent widening copy.
//! The local f32 products are widened before summation; the returned score
//! and value are rounded to the workspace precision once. The general graph
//! and final adjoints remain f32. No new transcendental approximation.
#![cfg(any(target_arch = "x86", target_arch = "x86_64"))]
use super::{blocked_glm::Model, fixed_dot, glm_lane, Family, FixedData, Jet};
#[cfg(target_arch = "x86")]
use std::arch::x86::*;
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::*;
const BLOCK: usize = 8;

#[target_feature(enable = "avx2")]
pub(super) unsafe fn load32<D: FixedData>(xs: &[D]) -> __m256 {
    if let Some(v) = D::as_f32_slice(xs) {
        unsafe { _mm256_loadu_ps(v[..8].as_ptr()) }
    } else if let Some(v) = D::as_bfloat16_words(xs) {
        let words = unsafe { _mm_loadu_si128(v[..8].as_ptr().cast()) };
        _mm256_castsi256_ps(_mm256_slli_epi32::<16>(_mm256_cvtepu16_epi32(words)))
    } else if let Some(v) =
        D::as_binary16_words(xs).filter(|_| std::is_x86_feature_detected!("f16c"))
    {
        unsafe { half8(v) }
    } else {
        let a: [f32; 8] = std::array::from_fn(|j| {
            let x: f64 = xs[j].into();
            x as f32
        });
        unsafe { _mm256_loadu_ps(a.as_ptr()) }
    }
}
/// Only called after a separate F16C feature check. Widening is exact.
#[target_feature(enable = "avx2,f16c")]
unsafe fn half8(xs: &[u16]) -> __m256 {
    let words = unsafe { _mm_loadu_si128(xs[..8].as_ptr().cast()) };
    _mm256_cvtph_ps(words)
}
#[target_feature(enable = "avx2,f16c")]
unsafe fn half4(xs: &[u16]) -> __m128 {
    let words = unsafe { _mm_loadl_epi64(xs[..4].as_ptr().cast()) };
    _mm_cvtph_ps(words)
}
#[target_feature(enable = "avx2")]
pub(super) unsafe fn load4_as32<D: FixedData>(xs: &[D]) -> __m128 {
    if let Some(v) = D::as_bfloat16_words(xs) {
        let words = unsafe { _mm_loadl_epi64(v[..4].as_ptr().cast()) };
        _mm_castsi128_ps(_mm_slli_epi32::<16>(_mm_cvtepu16_epi32(words)))
    } else if let Some(v) =
        D::as_binary16_words(xs).filter(|_| std::is_x86_feature_detected!("f16c"))
    {
        unsafe { half4(v) }
    } else {
        let a: [f32; 4] = std::array::from_fn(|j| {
            let x: f64 = xs[j].into();
            x as f32
        });
        unsafe { _mm_loadu_ps(a.as_ptr()) }
    }
}
#[derive(Clone, Copy)]
struct Wide([__m256d; 2]);
impl Wide {
    #[target_feature(enable = "avx2")]
    unsafe fn accumulate(&mut self, x: __m256) {
        self.0[0] = _mm256_add_pd(self.0[0], _mm256_cvtps_pd(_mm256_castps256_ps128(x)));
        self.0[1] = _mm256_add_pd(self.0[1], _mm256_cvtps_pd(_mm256_extractf128_ps::<1>(x)));
    }
    #[target_feature(enable = "avx2")]
    unsafe fn reduce(self) -> f64 {
        let mut a = [0.; 8];
        unsafe {
            _mm256_storeu_pd(a.as_mut_ptr(), self.0[0]);
            _mm256_storeu_pd(a.as_mut_ptr().add(4), self.0[1]);
        }
        a.into_iter().fold(0., |a, b| a + b)
    }
}
#[allow(clippy::too_many_arguments)]
#[target_feature(enable = "avx2")]
pub(super) unsafe fn avx2<const N: usize, T: Jet, D: FixedData>(
    model: Model,
    matrix: &[D],
    y: &[D],
    x: &[T; N],
    scale: T,
    inv: T,
    score: &mut [T],
) -> T {
    const L: usize = 8;
    let zero = _mm256_setzero_ps();
    let one = _mm256_set1_ps(1.);
    let half = _mm256_set1_ps(-0.5);
    let invv = _mm256_set1_ps(inv.value() as f32);
    let invd = _mm256_set1_ps(inv.tangent() as f32);
    let sv = _mm256_set1_ps(scale.value() as f32);
    let sd = _mm256_set1_ps(scale.tangent() as f32);
    let beta: [__m256; N] = x.map(|v| _mm256_set1_ps(v.value() as f32));
    let direction: [__m256; N] = x.map(|v| _mm256_set1_ps(v.tangent() as f32));
    let (mut value, mut value_d, mut scale_g, mut scale_h) = (
        Wide([_mm256_setzero_pd(); 2]),
        Wide([_mm256_setzero_pd(); 2]),
        Wide([_mm256_setzero_pd(); 2]),
        Wide([_mm256_setzero_pd(); 2]),
    );
    let (mut gradient, mut product) = (
        [Wide([_mm256_setzero_pd(); 2]); N],
        [Wide([_mm256_setzero_pd(); 2]); N],
    );
    let full = y.len() / BLOCK * BLOCK;
    for i in (0..full).step_by(L) {
        let start = i / BLOCK * BLOCK * N + i % BLOCK;
        // Complete packets only, with validated dimensions. Unaligned loads.
        let cols: [__m256; N] =
            std::array::from_fn(|j| unsafe { load32(&matrix[start + j * BLOCK..]) });
        let (mut eta, mut ed) = (zero, zero);
        for j in 0..N {
            eta = _mm256_add_ps(eta, _mm256_mul_ps(cols[j], beta[j]));
            if T::DIRECTIONAL {
                ed = _mm256_add_ps(ed, _mm256_mul_ps(cols[j], direction[j]));
            }
        }
        let obs = unsafe { load32(&y[i..]) };
        let (v, w, s, dv, dw, ds) = match model {
            Model::FixedNormal => {
                let r = _mm256_sub_ps(eta, obs);
                let vv = _mm256_mul_ps(r, r);
                let dd = if T::DIRECTIONAL {
                    _mm256_add_ps(_mm256_mul_ps(ed, r), _mm256_mul_ps(r, ed))
                } else {
                    zero
                };
                (
                    vv,
                    _mm256_sub_ps(zero, r),
                    zero,
                    dd,
                    _mm256_sub_ps(zero, ed),
                    zero,
                )
            }
            Model::LogScaleNormal => {
                let r = _mm256_sub_ps(eta, obs);
                let z = _mm256_mul_ps(r, invv);
                let square = _mm256_mul_ps(z, z);
                let v = _mm256_sub_ps(_mm256_mul_ps(half, square), sv);
                let nz = _mm256_sub_ps(zero, z);
                let w = _mm256_mul_ps(nz, invv);
                let s = _mm256_sub_ps(square, one);
                if T::DIRECTIONAL {
                    let zd = _mm256_add_ps(_mm256_mul_ps(ed, invv), _mm256_mul_ps(r, invd));
                    let ds = _mm256_add_ps(_mm256_mul_ps(zd, z), _mm256_mul_ps(z, zd));
                    let dv = _mm256_sub_ps(_mm256_mul_ps(half, ds), sd);
                    let dw = _mm256_add_ps(
                        _mm256_mul_ps(_mm256_sub_ps(zero, zd), invv),
                        _mm256_mul_ps(nz, invd),
                    );
                    (v, w, s, dv, dw, ds)
                } else {
                    (v, w, s, zero, zero, zero)
                }
            }
            Model::Bernoulli => {
                // Stable reference transcendentals, SIMD prediction and
                // accumulation. Reject nonfinite predictor or tangent.
                let mut z = [0.; L];
                let mut dz = [0.; L];
                let mut labels = [0.; L];
                unsafe {
                    _mm256_storeu_ps(z.as_mut_ptr(), eta);
                    _mm256_storeu_ps(dz.as_mut_ptr(), ed);
                    _mm256_storeu_ps(labels.as_mut_ptr(), obs);
                }
                if z.iter().chain(&dz).any(|x| !x.is_finite()) {
                    return T::c(f64::NAN);
                }
                let (mut vs, mut ws, mut dvs, mut dws) = ([0.; L], [0.; L], [0.; L], [0.; L]);
                for j in 0..L {
                    let (v, w, c) = super::precision::bernoulli32(z[j], labels[j].into());
                    vs[j] = v;
                    ws[j] = w;
                    if T::DIRECTIONAL {
                        dvs[j] = w * dz[j];
                        dws[j] = c * dz[j];
                    }
                }
                unsafe {
                    (
                        _mm256_loadu_ps(vs.as_ptr()),
                        _mm256_loadu_ps(ws.as_ptr()),
                        zero,
                        _mm256_loadu_ps(dvs.as_ptr()),
                        _mm256_loadu_ps(dws.as_ptr()),
                        zero,
                    )
                }
            }
            Model::Poisson => {
                // The scalar library exponential is unchanged. Check every
                // predictor before evaluating it, including derivative inputs.
                let mut z = [0.; L];
                unsafe { _mm256_storeu_ps(z.as_mut_ptr(), eta) };
                if z.iter().any(|v| !v.is_finite()) {
                    return T::c(f64::NAN);
                }
                let rates = z.map(f32::exp);
                let rate = unsafe { _mm256_loadu_ps(rates.as_ptr()) };
                let v = _mm256_sub_ps(_mm256_mul_ps(obs, eta), rate);
                let w = _mm256_sub_ps(obs, rate);
                if T::DIRECTIONAL {
                    let dr = _mm256_mul_ps(rate, ed);
                    (
                        v,
                        w,
                        zero,
                        _mm256_sub_ps(_mm256_mul_ps(obs, ed), dr),
                        _mm256_sub_ps(zero, dr),
                        zero,
                    )
                } else {
                    (v, w, zero, zero, zero, zero)
                }
            }
        };
        unsafe { value.accumulate(v) };
        unsafe { scale_g.accumulate(s) };
        for j in 0..N {
            unsafe { gradient[j].accumulate(_mm256_mul_ps(w, cols[j])) };
        }
        if T::DIRECTIONAL {
            unsafe { value_d.accumulate(dv) };
            unsafe { scale_h.accumulate(ds) };
            for j in 0..N {
                unsafe { product[j].accumulate(_mm256_mul_ps(dw, cols[j])) };
            }
        }
    }
    let mut total = unsafe { value.reduce() };
    let mut total_d = unsafe { value_d.reduce() };
    let mut g: [f64; N] = std::array::from_fn(|j| unsafe { gradient[j].reduce() });
    let mut h: [f64; N] = std::array::from_fn(|j| unsafe { product[j].reduce() });
    let mut gs = unsafe { scale_g.reduce() };
    let mut hs = unsafe { scale_h.reduce() };
    for (i, &yi) in y.iter().enumerate().skip(full) {
        let row: &[D; N] = matrix[i * N..(i + 1) * N].try_into().unwrap();
        let eta = fixed_dot(row, x);
        let (v, w, s) = match model {
            Model::FixedNormal => {
                let r = eta - T::c(yi.into());
                (r * r, -r, T::c(0.))
            }
            Model::LogScaleNormal => glm_lane(Family::NormalLogScale, eta, yi.into(), scale, inv),
            Model::Poisson => glm_lane(Family::PoissonLog, eta, yi.into(), scale, inv),
            Model::Bernoulli => glm_lane(Family::BernoulliLogit, eta, yi.into(), scale, inv),
        };
        total += v.value();
        total_d += v.tangent();
        gs += s.value();
        hs += s.tangent();
        for j in 0..N {
            let z = w * T::c(row[j].into());
            g[j] += z.value();
            h[j] += z.tangent();
        }
    }
    for j in 0..N {
        score[j] = T::input(g[j], h[j]);
    }
    if model == Model::LogScaleNormal {
        score[N] = T::input(gs, hs);
    }
    T::input(total, total_d)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4_bulk::{BFloat16, Binary16, SimdBackend};
    #[target_feature(enable = "avx2")]
    unsafe fn verify<D: FixedData>(words: &[D]) {
        for chunk in words.chunks_exact(8) {
            let expected: [f32; 8] = std::array::from_fn(|i| {
                let x: f64 = chunk[i].into();
                x as f32
            });
            // Caller validated CPU feature; each packet is exactly 8 words.
            let mut actual = [0.; 8];
            unsafe {
                _mm256_storeu_ps(actual.as_mut_ptr(), load32(chunk));
            }
            for i in 0..8 {
                assert_eq!(actual[i].to_bits(), expected[i].to_bits());
            }
            for offset in [0, 4] {
                let mut actual = [0.; 4];
                unsafe {
                    _mm_storeu_ps(actual.as_mut_ptr(), load4_as32(&chunk[offset..]));
                }
                for i in 0..4 {
                    assert_eq!(actual[i].to_bits(), expected[offset + i].to_bits());
                }
            }
        }
    }
    #[test]
    fn half_packet_decoders_preserve_every_finite_word() {
        let h = (0..=u16::MAX)
            .filter(|w| w & 0x7fff < 0x7c00)
            .map(Binary16::from_bits)
            .collect::<Vec<_>>();
        let b = (0..=u16::MAX)
            .filter(|w| w & 0x7fff < 0x7f80)
            .map(BFloat16::from_bits)
            .collect::<Vec<_>>();
        if SimdBackend::Avx2.available() {
            unsafe {
                verify(&h);
                verify(&b);
            }
        }
    }
}
