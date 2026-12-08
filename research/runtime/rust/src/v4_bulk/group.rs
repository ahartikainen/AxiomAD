//! Exact data aggregation for repeated bit-identical predictor rows.
//! Mathematical sufficient statistics are exact integers. Subsequent machine
//! arithmetic and reduction order differ from the ungrouped reference.
use super::{Family, LIMIT};
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct GroupAttempt {
    pub register: usize,
    pub original_rows: usize,
    pub grouped_rows: usize,
    pub applied: bool,
}

pub(super) struct GroupData {
    pub matrix: Vec<f64>,
    pub counts: Vec<f64>,
    pub sums: Vec<f64>,
}

/// The baseline plan has already admitted finite design values, labels and
/// counts. Preserve distinct signed-zero bit patterns and first-occurrence
/// order. Hash equality, not just hash equality of digests, defines a group.
pub(super) fn aggregate(family: Family, matrix: &[f64], y: &[f64]) -> GroupData {
    debug_assert!(matches!(
        family,
        Family::BernoulliLogit | Family::PoissonLog
    ));
    debug_assert!(!y.is_empty() && y.len() <= LIMIT);
    let p = matrix.len() / y.len();
    let mut groups = HashMap::<Vec<u64>, usize>::new();
    let mut key = Vec::with_capacity(p);
    let mut unique = Vec::new();
    let mut counts = Vec::<u64>::new();
    let mut sums = Vec::<u64>::new();
    for (row, &yi) in matrix.chunks_exact(p).zip(y) {
        key.clear();
        key.extend(row.iter().map(|x| x.to_bits()));
        let i = if let Some(&i) = groups.get(key.as_slice()) {
            i
        } else {
            let i = counts.len();
            groups.insert(key.clone(), i);
            unique.extend_from_slice(row);
            counts.push(0);
            sums.push(0);
            i
        };
        counts[i] += 1;
        sums[i] += yi as u64;
    }
    // LIMIT * i32::MAX < 2^53: each integer is exactly representable.
    debug_assert!(sums.iter().all(|&s| s <= (1u64 << 53)));
    GroupData {
        matrix: unique,
        counts: counts.into_iter().map(|x| x as f64).collect(),
        sums: sums.into_iter().map(|x| x as f64).collect(),
    }
}
