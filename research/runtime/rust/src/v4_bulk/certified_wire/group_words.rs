//! Bounded word-level encoding shared by the certified runtime and extraction.

/// Append an exact copy of `words`, or leave `out` unchanged if it would
/// exceed the protocol's 256-word limit. No partial append on rejection.
pub fn append_words(out: &mut Vec<u64>, words: &[u64]) -> bool {
    if out.len() > 256 || words.len() > 256 - out.len() {
        return false;
    }
    let mut i = 0;
    while i < words.len() {
        out.push(words[i]);
        i += 1;
    }
    true
}

/// A scalar has width one; a vector has width 1 through 24.
/// Active groups carry one direction word per value word.
pub fn valid_group(tag: u64, active: bool, n: usize, d: usize) -> bool {
    if n == 0 || n > 24 || tag > 1 || (tag == 0 && n != 1) {
        return false;
    }
    if active {
        d == n
    } else {
        d == 0
    }
}

pub fn activity_word(active: bool) -> u64 {
    if active {
        1
    } else {
        0
    }
}

/// The validated header of a single group, followed by its value and
/// (if active) direction lanes. `tag = 0` is scalar, `tag = 1` is vector.
/// Invalid shape or capacity leaves the output unchanged.
pub fn append_group(
    out: &mut Vec<u64>,
    tag: u64,
    active: bool,
    words: &[u64],
    direction: &[u64],
) -> bool {
    let n = words.len();
    let d = direction.len();
    if !valid_group(tag, active, n, d) {
        return false;
    }
    if out.len() > 256 || 3 + n + d > 256 - out.len() {
        return false;
    }
    out.push(tag);
    out.push(n as u64);
    out.push(activity_word(active));
    // The total capacity check above implies both appends succeed.
    let first = append_words(out, words);
    let second = append_words(out, direction);
    first && second
}
