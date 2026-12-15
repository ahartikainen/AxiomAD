//! Staged, native extremum preparation composed from existing components.
#[path = "structured_matrix_grid.rs"]
pub mod structured_matrix_grid;
#[path = "structured_selection.rs"]
pub mod structured_selection;
#[path = "structured_workspace.rs"]
pub mod structured_workspace;
use structured_matrix_grid::{KeyInput, finite_keys};
use structured_selection::unique_min_key;
use structured_workspace::selected_seed;

/// Exact activity shape, finite key admission, unique winner, and one dense
/// seed array. Weight/zero numeric validity belongs to the downstream AD core.
pub fn prepare_extremum<T: Copy>(inputs: &[KeyInput], active_len: usize, maximum: bool,
                                  weight: T, zero: T) -> Option<(usize, Vec<T>)> {
    if inputs.len() != active_len { return None; }
    let keys = match finite_keys(inputs, maximum) { Some(v) => v, None => return None };
    let selected = match unique_min_key(&keys) { Some(v) => v, None => return None };
    let seeds = match selected_seed(inputs.len(), selected, weight, zero) {
        Some(v) => v, None => return None,
    };
    Some((selected, seeds))
}
