//! Staged, independently extractable workspace components.
//! No change to the certified scalar implementation or previous audit locks.

pub const LIMIT: usize = 1_048_576;

/// Produce a dense reverse-seed tape for one selected position. All other
/// positions get the supplied zero. Numeric admission remains the caller's
/// responsibility; this is a generic, exact memory initialization policy.
pub fn selected_seed<T: Copy>(total: usize, selected: usize, weight: T, zero: T) -> Option<Vec<T>> {
    if total == 0 || total > LIMIT || selected >= total { return None; }
    let mut seeds = Vec::new();
    let mut i = 0;
    while i < total {
        seeds.push(if i == selected { weight } else { zero });
        i += 1;
    }
    Some(seeds)
}

/// Monotone, contiguous arena placement. Return the initial boundary and
/// the end boundary of every requested span, in request order. Zero-sized
/// spans occupy no cells. The number of boundaries is also bounded.
/// Invalid shape or capacity returns None, never a partial allocation.
pub fn arena_boundaries(sizes: &[usize], base: usize, limit: usize) -> Option<Vec<usize>> {
    if limit > LIMIT || base > limit || sizes.len() >= LIMIT { return None; }
    let mut ends = Vec::new();
    ends.push(base);
    let mut cursor = base;
    let mut i = 0;
    while i < sizes.len() {
        let size = sizes[i];
        if size > limit - cursor { return None; }
        cursor += size;
        ends.push(cursor);
        i += 1;
    }
    Some(ends)
}

/// The sample-SD tail uses absolute tape indices, after the sum prefix and
/// two count inputs. The result is independent of the actual numeric values.
pub enum SdOp {
    Div(usize, usize),
    Sub(usize, usize),
    Square(usize),
    Add(usize, usize),
    Sqrt(usize),
}

/// Complete mean/centering/square/variance/sqrt suffix for the sample SD
/// plan. The prefix contains n-1 additions, with n+2 input positions.
/// All indices are bounded by the admitted total 5*n+3.
pub fn sample_sd_tail(n: usize) -> Option<(Vec<SdOp>, usize)> {
    if n < 2 || n > (LIMIT - 3) / 5 { return None; }
    let mean = 2*n+1;
    let mut code = Vec::new();
    code.push(SdOp::Div(mean-1,n));
    let mut i = 0;
    while i < n {
        let center = 2*n+2 + if i == 0 { 0 } else { 3*i-1 };
        code.push(SdOp::Sub(i,mean));
        code.push(SdOp::Square(center));
        if i != 0 { code.push(SdOp::Add(center-1,center+1)); }
        i += 1;
    }
    code.push(SdOp::Div(5*n,n+1));
    code.push(SdOp::Sqrt(5*n+1));
    Some((code,5*n+2))
}
