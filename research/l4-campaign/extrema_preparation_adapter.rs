//! Candidate adapter to the rounded seeded AD core. The extracted preparation
//! contract covers the key/selection/seed function, not this outer conversion
//! or the actual full AD invocation. Existing registered paths are unchanged.
use super::*;
#[path = "extrema_preparation.rs"]
mod preparation;
use preparation::structured_matrix_grid::KeyInput;

pub fn extrema_prepared_ad(inputs: &[ActiveWord], active: &[bool], maximum: bool,
                           weight: ActiveWord) -> Option<(usize, RoundedResult)> {
    // Reject excessive or malformed shapes before allocating a key input copy.
    if inputs.len() != active.len() || inputs.is_empty() || inputs.len() > MAX_NODES {
        return None;
    }
    let words: Vec<_> = inputs.iter().map(|x| KeyInput { value: x.value, direction: x.direction }).collect();
    let (selected,seeds) = preparation::prepare_extremum(&words,active.len(),maximum,weight,
                                                         ActiveWord { value:0,direction:0 })?;
    Some((selected,seeded_ad(inputs,active,&[],&seeds)?))
}

#[cfg(test)]
#[path = "extrema_preparation_tests.rs"]
mod tests;
