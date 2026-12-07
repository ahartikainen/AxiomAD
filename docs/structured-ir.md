# Structured portable IR V3 (research specification)

Status: round 11. V1/V2 remain available; V3 is a new, experimental vector-register runtime, not a breaking change to V2. The canonical structured *subset* below is the contract for new native operator work. General tensor shapes, loops, solvers, special functions and model import are not yet standardized.

## Syntax and mathematical semantics

ASCII, LF-separated, canonical space separators. The header is `AXIOMAD 3` followed by `inputs D P shape...`: fixed data count, parameter count and vector widths in most-recent-first order. External input vectors and their directions are flattened in that same order. Addresses are register depths, with zero denoting the newest register. Each operation creates a register; `output` is final. Matrix coefficients are row-major comma-separated postfix expressions using `l:signed_numerator:positive_denominator`, `d:index`, `p:index`, `+`, `*`, `~`. Literal integer magnitude and denominator are bounded by 2^53-1. Fixed data are supplied during preparation; active data and input vectors during execution.

| Wire instruction | Exact interpretation |
|---|---|
| `mat r m n c...` | Dense m by n matrix times input of width n |
| `diag r n c...` | n coefficients on a diagonal |
| `csr r m n k i j c ...` | k unique sorted coordinate triples; all other entries zero |
| `lowrank r m n k u... v...` | U (m by k), V (k by n); apply V then U |
| `kron r ma na mb nb a... b...` | A tensor B, dimensions ma*mb by na*nb; row-major Kronecker convention |
| `unary r op` | Elementwise neg, square, exp, log, inv; log requires positive and inv nonzero input |
| `add r s`, `mul r s` | Equal-width vector addition and elementwise product |
| `sum r` | Reduce to width one; empty sum zero |
| `copy r` | Reuse a vector |
| `output r` | Selected register |

Explicit low-rank and Kronecker factors are retained and evaluated by two axis actions, not materialized as dense products. Coefficients in either factor may depend on parameters. Empty widths and zero rank are supported; Kronecker factor dimensions must be positive. Multiple input vectors and reused register reads are supported. Output, input and seed directions are explicit. The differentiated pullback is an HVP for scalar output, fixed input, constant unit seed. `Prepared::value_and_jvp` runs the forward path without a reverse sweep. `Prepared::run` returns value, JVP, parameter VJP and differentiated VJP, input VJP and differentiated VJP. The V3 implementation uses the full primal tape; logical slot counts are not measured memory bytes.

## Numerical policy and preparation

`Ordered` is the default: no automatic algebraic restructuring. Explicit factorized instructions use their prescribed evaluation order. Native staged coefficient calculations and all native execution use binary64; Python V2 can fold fixed coefficients as exact rationals. Neither ordered policy nor the exact mathematical proofs imply bitwise equivalence with V2. All executed primitive operations check finiteness and domain validity. The native implementation does not supply a certified floating-point error bound.

`Reassociate` is explicit opt-in. It may change rounding, cancellation, overflow and exceptional behavior. It recognizes diagonal and sparse patterns, and searches bounded exact-integer low-rank and Kronecker representations, checking reconstructed integer coefficients with checked arithmetic. The integer search is limited to fixed prepared values with magnitude at most 2^26, rank at most four, bounded shape trials and checked integer intermediates. Reconstructed factors must be representable. It does not infer approximate rank or recognize a parameter-dependent structure from one sample. Mixed preparation may split a matrix into a fixed recognized operator plus sparse active residual when estimated work/storage are profitable. Dense fallback is always available for valid within-budget dense input. Recognition is incomplete by design and the cost heuristic does not guarantee global optimality or a speedup. Changing fixed data requires new preparation. No native IEEE or interval certificate is implied by successful recognition.

The native parser checks version, shapes, addresses, resource bounds, coefficient syntax, finite fixed/active inputs and domain conditions. Bounds include 64 MiB input text, 100000 wire instructions, one million cumulative vector slots/coefficients or scalar nodes, 256 coefficient tokens and 100 million estimated matvec terms. These are engineering limits, not a hardened untrusted-input sandbox. V2 input is accepted by the structured executor; not all malformed-input behavior or rounding semantics match legacy V2.

## Formal and executable conformance

`StructuredWire.lean` defines typed storage and plans, exact forward and transpose semantics, lowering of certified fixed operators, rank/Kronecker axis contractions, register-depth arithmetic and text emission accounting. `StructuredAD.lean` proves exact axis-action pairing and local differentiated pullbacks along admissible curves, including shared coefficient cotangents. The exported fixture is checked by Mathlib CI and independently executed by Rust. The Python V2 rational oracle is used for generated small cases; its dense expansions are test-only. This is not a complete parser roundtrip theorem, whole-program native lowering proof, or Lean-to-Rust refinement. The V3 nonlinear graph, coefficient staging, machine arithmetic and allocation/indexing implementation still need formal refinement. See `VERIFICATION.md`.
