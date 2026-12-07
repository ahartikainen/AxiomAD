//! Bounded candidate search on prepared coefficients. No active values are read.
//! Integer factorizations are checked by exact i128 reconstruction, not tolerance.
use super::Coeff;

pub(super) enum Choice {
    Dense,
    Diagonal(Vec<Coeff>),
    Sparse(Vec<usize>, Vec<(usize, Coeff)>),
    Runs(Vec<(usize, usize)>, Vec<Coeff>),
    LowRank(usize, Vec<Coeff>, Vec<Coeff>),
    Kron([usize; 4], Vec<Coeff>, Vec<Coeff>),
}

/// Cost and resource accounting for a candidate, using the same logical units
/// as native preparation. Extra slots exclude the final output.
#[derive(Clone, Copy)]
pub(super) struct Resources {
    pub work: usize,
    pub storage: usize,
    pub extra: usize,
    pub score: usize,
}
pub(super) fn resources(m: usize, n: usize, c: &Choice) -> Resources {
    let (work, storage, extra, score) = match c {
        Choice::Dense => (m * n, m * n, 0, 2 * m * n),
        Choice::Diagonal(d) => (d.len(), d.len(), 0, 2 * d.len()),
        Choice::Sparse(o, e) => (e.len(), e.len(), 0, 3 * e.len() + o.len()),
        Choice::Runs(rows, e) => (e.len(), e.len(), 0, 2 * e.len() + 2 * rows.len() + 1),
        Choice::LowRank(k, u, v) => (
            u.len() + v.len(),
            u.len() + v.len(),
            *k,
            2 * (u.len() + v.len()) + k,
        ),
        Choice::Kron([ma, na, mb, nb], a, b) => {
            let work = na * mb * nb + ma * na * mb;
            (
                work,
                a.len() + b.len(),
                na * mb,
                work + a.len() + b.len() + na * mb,
            )
        }
    };
    Resources {
        work,
        storage,
        extra,
        score,
    }
}

const BOUND: i128 = 1 << 26;
const RANK_BUDGET: usize = 4;
const KRON_MAX_TRIALS: usize = 256;
const KRON_ENTRY_BUDGET: usize = 8_388_608;
const SEARCH_ENTRIES: usize = 262_144;
fn bounded(a: i128) -> bool {
    (-BOUND..=BOUND).contains(&a)
}
fn ints(c: &[Coeff]) -> Option<Vec<i128>> {
    c.iter()
        .map(|a| match *a {
            Coeff::Fixed(v) if v.fract() == 0.0 && v.abs() <= BOUND as f64 => Some(v as i128),
            _ => None,
        })
        .collect()
}
fn fixed(a: Vec<i128>) -> Vec<Coeff> {
    a.into_iter().map(|x| Coeff::Fixed(x as f64)).collect()
}
fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Peel an integer rank-one term from a nonzero row. If the primitive row
/// cannot give an integer pivot column, reject rather than round a factor.
fn peel(m: usize, n: usize, r: &mut [i128]) -> Option<(Vec<i128>, Vec<i128>)> {
    let pivot = r.iter().position(|&x| x != 0)?;
    let i = pivot / n;
    let j = pivot % n;
    let row = &r[i * n..(i + 1) * n];
    let g = row.iter().fold(0, |a, &b| gcd(a, b));
    let v: Vec<_> = row.iter().map(|&x| x / g).collect();
    let p = v[j];
    let u: Vec<_> = (0..m)
        .map(|i| {
            let x = r[i * n + j];
            if x % p == 0 && bounded(x / p) {
                Some(x / p)
            } else {
                None
            }
        })
        .collect::<Option<_>>()?;
    for i in 0..m {
        for j in 0..n {
            let t = r[i * n + j].checked_sub(u[i].checked_mul(v[j])?)?;
            if !bounded(t) {
                return None;
            }
            r[i * n + j] = t;
        }
    }
    Some((u, v))
}
fn rank(m: usize, n: usize, a: &[i128], cap: usize) -> Option<(usize, Vec<i128>, Vec<i128>)> {
    let mut r = a.to_vec();
    let mut fs = Vec::new();
    while r.iter().any(|&v| v != 0) {
        if fs.len() == cap {
            return None;
        }
        fs.push(peel(m, n, &mut r)?);
    }
    let k = fs.len();
    let mut u = Vec::with_capacity(m * k);
    let mut v = Vec::with_capacity(k * n);
    for i in 0..m {
        for f in &fs {
            u.push(f.0[i]);
        }
    }
    for f in &fs {
        v.extend(&f.1);
    }
    // Independent certificate: every original entry reconstructed using
    // bounded integers (k<=4; products and sums far below i128 overflow).
    for i in 0..m {
        for j in 0..n {
            let z = (0..k).try_fold(0i128, |s, l| {
                s.checked_add(u[i * k + l].checked_mul(v[l * n + j])?)
            })?;
            if z != a[i * n + j] {
                return None;
            }
        }
    }
    Some((k, u, v))
}
fn divisors(n: usize) -> Vec<usize> {
    (1..=n).filter(|x| n % x == 0).collect()
}
fn kron(m: usize, n: usize, a: &[i128], ma: usize, na: usize) -> Option<(Vec<i128>, Vec<i128>)> {
    let mb = m / ma;
    let nb = n / na;
    // Obtain a candidate from one nonzero block. Unlike reshaping the whole
    // matrix for every trial, this allocates only the proposed factors and
    // rejects nonseparable matrices as soon as a certificate entry disagrees.
    let pivot = a.iter().position(|&x| x != 0)?;
    let i = pivot / n;
    let j = pivot % n;
    let (ia, ib, ja, jb) = (i / mb, i % mb, j / nb, j % nb);
    let mut v = Vec::with_capacity(mb * nb);
    for k in 0..mb {
        for l in 0..nb {
            v.push(a[(ia * mb + k) * n + ja * nb + l]);
        }
    }
    let g = v.iter().fold(0, |x, &y| gcd(x, y));
    for z in &mut v {
        *z /= g;
    }
    let p = v[ib * nb + jb];
    let mut u = Vec::with_capacity(ma * na);
    for k in 0..ma {
        for l in 0..na {
            let z = a[(k * mb + ib) * n + l * nb + jb];
            if z % p != 0 || !bounded(z / p) {
                return None;
            }
            u.push(z / p);
        }
    }
    // Independent certificate in the original row-major layout.
    for i in 0..m {
        for j in 0..n {
            if u[(i / mb) * na + j / nb].checked_mul(v[(i % mb) * nb + j % nb])? != a[i * n + j] {
                return None;
            }
        }
    }
    Some((u, v))
}

pub(super) fn recognize(m: usize, n: usize, c: &[Coeff]) -> Choice {
    if m == n
        && c.iter()
            .enumerate()
            .all(|(k, a)| k / n == k % n || a.zero())
    {
        return Choice::Diagonal((0..m).map(|i| c[i * n + i]).collect());
    }
    let nnz = c.iter().filter(|a| !a.zero()).count();
    let mut score = 2 * c.len(); // terms + stored scalar payload
    let mut best = Choice::Dense;
    let sparse_score = 3 * nnz + m + 1; // terms + values + column indices + row offsets
    if sparse_score < score {
        let mut offsets = vec![0];
        let mut entries = Vec::with_capacity(nnz);
        for i in 0..m {
            for j in 0..n {
                let a = c[i * n + j];
                if !a.zero() {
                    entries.push((j, a));
                }
            }
            offsets.push(entries.len());
        }
        best = Choice::Sparse(offsets, entries);
        score = sparse_score;
    }
    if m > 0 && n > 0 {
        let rows: Vec<_> = (0..m)
            .map(|i| {
                let row = &c[i * n..(i + 1) * n];
                match (
                    row.iter().position(|a| !a.zero()),
                    row.iter().rposition(|a| !a.zero()),
                ) {
                    (Some(a), Some(b)) => (a, b - a + 1),
                    _ => (0, 0),
                }
            })
            .collect();
        let count: usize = rows.iter().map(|r| r.1).sum();
        let cost = 2 * count + 2 * m + 1;
        if cost < score {
            let entries = rows
                .iter()
                .enumerate()
                .flat_map(|(i, &(s, w))| c[i * n + s..i * n + s + w].iter().copied())
                .collect();
            best = Choice::Runs(rows, entries);
            score = cost;
        }
    }
    if c.is_empty() || c.len() > SEARCH_ENTRIES || m < 2 || n < 2 {
        return best;
    }
    let Some(a) = ints(c) else {
        return best;
    };
    if let Some((k, u, v)) = rank(m, n, &a, RANK_BUDGET) {
        let cost = 2 * k * (m + n) + k; // include intermediate slots
        if cost < score {
            best = Choice::LowRank(k, fixed(u), fixed(v));
            score = cost;
        }
    }
    let mut shapes = Vec::new();
    for ma in divisors(m) {
        for na in divisors(n) {
            let mb = m / ma;
            let nb = n / na;
            if ma * na <= 1 || mb * nb <= 1 {
                continue;
            }
            let terms = na * mb * nb + ma * na * mb;
            let cost = terms + ma * na + mb * nb + na * mb;
            if cost < score {
                shapes.push((cost, ma, na, mb, nb));
            }
        }
    }
    shapes.sort_unstable();
    let trials = (KRON_ENTRY_BUDGET / c.len()).clamp(32, KRON_MAX_TRIALS);
    for (cost, ma, na, mb, nb) in shapes.into_iter().take(trials) {
        if cost >= score {
            break;
        }
        if let Some((u, v)) = kron(m, n, &a, ma, na) {
            best = Choice::Kron([ma, na, mb, nb], fixed(u), fixed(v));
            break;
        }
    }
    best
}
