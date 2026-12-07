# Lowered MIR regression inputs

`eight_schools_centered.sexp`, `eight_schools_noncentered.sexp` and `blr.sexp`
are the unchanged lowered MIR snapshots from the AxiomAD PosteriorDB study,
produced using stanc3 v2.40.0, PosteriorDB 1.1.0 at revision
`299b77cfbf813ba581620622b2826592512b5d98`. They come from the user-supplied
study archive; original source hashes are in `../../stan_subset.py`.
`generic.sexp` was produced locally from the new `generic.stan` using
`stanc --O0 --debug-mir generic.stan`. The path field is diagnostic only.
These are compiler outputs, not general trusted source semantics proofs.
