//! Candidate-free ordered exact binary64 dot-product AD.
//! Each pair of operands and directions is independent and active.
//! Every local product jet and both accumulation prefixes must be exact.
use crate::exact_arithmetic::{exact_add_jet, exact_mul_jet, BinaryJet};

/// One pair of independent active coordinates and their directions.
#[derive(Clone, Copy)]
pub struct DotLane {
    pub left: u64,
    pub right: u64,
    pub dleft: u64,
    pub dright: u64,
}

/// Compute one local product jet, with checked coordinate access.
/// Its gradient and HVP fields are also the corresponding dot-product
/// coordinates. This query has local admission, not whole-dot admission.
pub fn exact_dot_coordinate(lanes: &[DotLane], i: usize) -> Option<BinaryJet> {
    if i >= lanes.len() {
        return None;
    }
    let lane = lanes[i];
    exact_mul_jet(lane.left, lane.right, lane.dleft, lane.dright)
}

/// Advance the ordered value and tangent prefixes by one product jet.
#[allow(clippy::question_mark)]
fn exact_dot_step(lane: DotLane, acc: (u64, u64)) -> Option<(u64, u64)> {
    let p = match exact_mul_jet(lane.left, lane.right, lane.dleft, lane.dright) {
        Some(p) => p,
        None => return None,
    };
    let z = match exact_add_jet(acc.0, p.value, acc.1, p.tangent) {
        Some(z) => z,
        None => return None,
    };
    Some((z.value, z.tangent))
}

/// Return (primal, JVP), with positive-zero seeds; reject any inadmissible step.
#[allow(clippy::question_mark)]
pub fn exact_dot_jet(lanes: &[DotLane]) -> Option<(u64, u64)> {
    let mut i = 0;
    let mut acc = (0, 0);
    while i < lanes.len() {
        match exact_dot_step(lanes[i], acc) {
            Some(z) => acc = z,
            None => return None,
        }
        i += 1;
    }
    Some(acc)
}
