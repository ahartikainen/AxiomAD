//! Integer-only reduction of a scalar V4 graph containing literals and negations.
//! Absolute register indices: inputs first, followed by operation rows.
use crate::native_guards::{bounded_add, finite_word, negate_word};

#[derive(Clone, Copy)]
pub enum NegationOp {
    Literal(u64),
    Neg(usize),
}

#[derive(Clone, Copy)]
pub enum Leaf {
    Input(usize),
    Literal(u64),
}

#[derive(Clone, Copy)]
pub struct Origin {
    pub leaf: Leaf,
    pub odd: bool,
}

/// Resolve just the selected ancestor path. Every step strictly decreases
/// its register index. The full graph validator below also checks dead rows.
pub fn resolve_path(inputs: usize, ops: &[NegationOp], output: usize) -> Option<Origin> {
    let mut r = output;
    let mut odd = false;
    let answer;
    loop {
        if r < inputs {
            answer = Some(Origin {
                leaf: Leaf::Input(r),
                odd,
            });
            break;
        }
        let i = r - inputs;
        if i >= ops.len() {
            answer = None;
            break;
        }
        match &ops[i] {
            NegationOp::Literal(w) => {
                answer = if finite_word(*w) {
                    Some(Origin {
                        leaf: Leaf::Literal(*w),
                        odd,
                    })
                } else {
                    None
                };
                break;
            }
            NegationOp::Neg(p) => {
                if *p >= r {
                    answer = None;
                    break;
                }
                r = *p;
                odd = !odd;
            }
        }
    }
    answer
}

/// Match V4's eager graph admission: even unused operations must be valid.
pub fn valid_graph(inputs: usize, ops: &[NegationOp], output: usize) -> bool {
    let n = match bounded_add(inputs, ops.len()) {
        Some(n) => n,
        None => return false,
    };
    if output >= n {
        return false;
    }
    let mut i = 0;
    let mut valid = true;
    while i < ops.len() {
        match &ops[i] {
            NegationOp::Literal(w) => {
                if !finite_word(*w) {
                    valid = false;
                    break;
                }
            }
            NegationOp::Neg(p) => {
                if *p >= inputs + i {
                    valid = false;
                    break;
                }
            }
        }
        i += 1;
    }
    valid
}

/// Number of active scalar inputs and the dense coordinate of the selected
/// input, if any. This deliberately does not depend on graph reachability.
pub fn active_projection(active: &[bool], selected: Option<usize>) -> (usize, Option<usize>) {
    let mut i = 0;
    let mut count = 0;
    let mut coordinate = None;
    while i < active.len() {
        if active[i] {
            if let Some(j) = selected {
                if j == i {
                    coordinate = Some(count);
                }
            }
            count += 1;
        }
        i += 1;
    }
    (count, coordinate)
}

#[derive(Clone, Copy)]
pub struct NegationPlan {
    origin: Origin,
    input_count: usize,
    active_count: usize,
    coordinate: Option<usize>,
}

/// Compile the raw scalar descriptor. The fields are private so subsequent
/// execution cannot be supplied a forged plan by safe Rust callers.
pub fn prepare(active: &[bool], ops: &[NegationOp], output: usize) -> Option<NegationPlan> {
    if !valid_graph(active.len(), ops, output) {
        return None;
    }
    let origin = match resolve_path(active.len(), ops, output) {
        Some(origin) => origin,
        None => return None,
    };
    let selected = match origin.leaf {
        Leaf::Input(i) => Some(i),
        Leaf::Literal(_) => None,
    };
    let (active_count, coordinate) = active_projection(active, selected);
    Some(NegationPlan {
        origin,
        input_count: active.len(),
        active_count,
        coordinate,
    })
}

fn finite_words(words: &[u64]) -> bool {
    let mut i = 0;
    let mut valid = true;
    while i < words.len() {
        if !finite_word(words[i]) {
            valid = false;
            break;
        }
        i += 1;
    }
    valid
}

#[derive(Clone, Copy)]
pub struct NegationResult {
    pub value: u64,
    pub tangent: u64,
    pub active_count: usize,
    pub coordinate: Option<usize>,
    pub score: u64,
}

impl NegationResult {
    /// All other gradient coordinates and all HVP coordinates are +0.
    pub fn gradient_word(&self, i: usize) -> Option<u64> {
        if i >= self.active_count {
            None
        } else {
            match self.coordinate {
                Some(j) if j == i => Some(self.score),
                _ => Some(0),
            }
        }
    }
    pub fn hvp_word(&self, i: usize) -> Option<u64> {
        if i < self.active_count {
            Some(0)
        } else {
            None
        }
    }
}

fn read_value(plan: NegationPlan, inputs: &[u64]) -> Option<u64> {
    if inputs.len() != plan.input_count || !finite_words(inputs) {
        return None;
    }
    match plan.origin.leaf {
        Leaf::Input(i) => {
            if i >= inputs.len() {
                None
            } else {
                Some(inputs[i])
            }
        }
        Leaf::Literal(w) => Some(w),
    }
}

fn read_tangent(plan: NegationPlan, direction: Option<&[u64]>) -> Option<u64> {
    match direction {
        None => Some(0),
        Some(d) => {
            if d.len() != plan.active_count || !finite_words(d) {
                return None;
            }
            match plan.coordinate {
                None => Some(0),
                Some(j) => {
                    if j >= d.len() {
                        None
                    } else {
                        Some(d[j])
                    }
                }
            }
        }
    }
}

fn finish(plan: NegationPlan, value: u64, tangent: u64) -> NegationResult {
    let (value, tangent, score) = if plan.origin.odd {
        (
            negate_word(value),
            negate_word(tangent),
            0xbff0_0000_0000_0000,
        )
    } else {
        (value, tangent, 0x3ff0_0000_0000_0000)
    };
    NegationResult {
        value,
        tangent,
        active_count: plan.active_count,
        coordinate: plan.coordinate,
        score,
    }
}

/// Execute the prepared graph. `None` direction denotes the first-order API.
/// Validate even unused input/direction words before publishing any result.
#[allow(clippy::question_mark)]
pub fn evaluate(
    plan: NegationPlan,
    inputs: &[u64],
    direction: Option<&[u64]>,
) -> Option<NegationResult> {
    let value = match read_value(plan, inputs) {
        Some(value) => value,
        None => return None,
    };
    let tangent = match read_tangent(plan, direction) {
        Some(tangent) => tangent,
        None => return None,
    };
    Some(finish(plan, value, tangent))
}

/// One-shot raw-word API: compile the actual graph, then execute it.
#[allow(clippy::question_mark)]
pub fn evaluate_graph(
    active: &[bool],
    ops: &[NegationOp],
    output: usize,
    inputs: &[u64],
    direction: Option<&[u64]>,
) -> Option<NegationResult> {
    let plan = match prepare(active, ops, output) {
        Some(plan) => plan,
        None => return None,
    };
    evaluate(plan, inputs, direction)
}
