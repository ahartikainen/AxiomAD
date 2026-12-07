# Structured portable IR V3 (research specification)

Status: round 12. V1/V2 remain available; V3 is a new, experimental vector-register runtime, not a breaking change to V2. The canonical structured *subset* below is the contract for new native operator work. General tensor shapes, loops, solvers, special functions and model import are not yet standardized.

## Syntax and mathematical semantics

ASCII, LF-separated, canonical space separators. The header is `AXIOMAD 3` followed by `inputs D P shape...`: fixed data count, parameter count and vector widths in most-recent-first order. External input vectors and their directions are flattened in that same order. Addresses are register depths, with zero denoting the newest register. Each operation creates a register; `output` is final. Matrix coefficients are row-major comma-separated postfix expressions using `l:signed_numerator:positive_denominator`, `d:index`, `p:index`, `+`, `*`, `~`. Literal integer magnitude and denominator are bounded by 2^53-1. Fixed data are supplied during preparation; active data and input vectors during execution.

| Wire instruction | Exact interpretation |
|---|---|
| `mat r m n c...` | Dense m by n matrix times input of width n |
| `diag r n c...` | n coefficients on a diagonal |
| `csr r m n k i j c ...` | k unique sorted coordinate triples; all other entries zero |
| `band r m n lo hi c...` | Consecutive row entries with column indices from min(n,max(0,i-lo)) inclusive to min(n,i+hi+1) exclusive; missing entries zero |
| `tri r n lower\|upper c...` | Square lower/upper triangular row-major packed entries, diagonal included |
| `block r k m1 n1 ... mk nk c...` | Rectangular diagonal blocks in block order, each row-major; all off-block entries zero; zero blocks allowed |
| `batchmat r m n outer inner c...` | Shared m by n coefficients applied to every outer batch and independent inner lane; input width outer*n*inner and output outer*m*inner, flattened (batch,row,lane) |
| `lowrank r m n k u... v...` | U (m by k), V (k by n); apply V then U |
| `kron r ma na mb nb a... b...` | A tensor B, dimensions ma*mb by na*nb; row-major Kronecker convention |
| `unary r op` | Elementwise neg, square, exp, log, inv; log requires positive and inv nonzero input |
| `add r s`, `mul r s` | Equal-width vector addition and elementwise product |
| `sum r` | Reduce to width one; empty sum zero |
| `copy r` | Reuse a vector |
| `output r` | Selected register |

Explicit low-rank and Kronecker factors are retained and evaluated by two axis actions, not materialized as dense products. Coefficients in either factor may depend on parameters. Empty widths and zero rank are supported; Kronecker factor dimensions must be positive. Multiple input vectors and reused register reads are supported. Output, input and seed directions are explicit. The differentiated pullback is an HVP for scalar output, fixed input, constant unit seed. `Prepared::value_and_jvp` runs the forward path without a reverse sweep. `Prepared::run` returns value, JVP, parameter VJP and differentiated VJP, input VJP and differentiated VJP. Full-tape `run_with_workspace(&mut Workspace, Kernel, ...)` reuses buffers and returns a borrowed output. `value_and_jvp` drops dead vectors after each instruction. `run_checkpointed(block, Kernel, ...)` saves live block frontiers, replays all instructions and reports retained primal slots, saved slots and replay instruction count. Logical slot counts are not measured memory bytes. All paths preserve domain checks for dead outputs.

## Numerical policy and preparation

`Ordered` is the default: no automatic algebraic restructuring. Explicit factorized instructions use their prescribed evaluation order. Native staged coefficient calculations and all native execution use binary64; Python V2 can fold fixed coefficients as exact rationals. Neither ordered policy nor the exact mathematical proofs imply bitwise equivalence with V2. All executed primitive operations check finiteness and domain validity. The native implementation does not supply a certified floating-point error bound.

`Reassociate` is explicit opt-in. It may change rounding, cancellation, overflow and exceptional behavior. It recognizes diagonal, sparse and contiguous row-run patterns, and searches bounded exact-integer low-rank and Kronecker representations, checking reconstructed integer coefficients with checked arithmetic. The integer search is limited to fixed prepared values with magnitude at most 2^26, rank at most four, bounded shape trials and checked integer intermediates. Reconstructed factors must be representable. It does not infer approximate rank or recognize a parameter-dependent structure from one sample. Mixed preparation may split a matrix into a fixed recognized operator plus sparse active residual when estimated work/storage are profitable. Dense fallback is always available for valid within-budget dense input. Recognition is incomplete by design and the cost heuristic does not guarantee global optimality or a speedup. Changing fixed data requires new preparation. No native IEEE or interval certificate is implied by successful recognition.

The native parser checks version, shapes, addresses, resource bounds, coefficient syntax, finite fixed/active inputs and domain conditions. Bounds include 64 MiB input text, 100000 wire instructions, one million cumulative vector slots/coefficients or scalar nodes, 256 coefficient tokens and 100 million estimated matvec terms. These are engineering limits, not a hardened untrusted-input sandbox. V2 input is accepted by the structured executor; not all malformed-input behavior or rounding semantics match legacy V2.

## Formal and executable conformance

`StructuredWire.lean` defines typed storage and plans, exact forward and transpose semantics, lowering of certified fixed operators, rank/Kronecker axis contractions, register-depth arithmetic and text emission accounting. `StructuredAD.lean` proves exact axis-action pairing and local differentiated pullbacks along admissible curves, including shared coefficient cotangents. The exported fixture is checked by Mathlib CI and independently executed by Rust. The Python V2 rational oracle is used for generated small cases; its dense expansions are test-only. This is not a complete parser roundtrip theorem, whole-program native lowering proof, or Lean-to-Rust refinement. The V3 nonlinear graph, coefficient staging, machine arithmetic and allocation/indexing implementation still need formal refinement. See `VERIFICATION.md`.


## Round 12 extensions

`Kernel::Auto` dispatches forward lane AXPY to AVX2 when supported; otherwise
scalar. `Kernel::Scalar` explicitly selects scalar. Each lane retains the
ordered product/add sequence; reverse remains scalar. `AdaptivePrepared` is an
opt-in calibration API: select among ordered/reassociated V3 and eligible V2
scalar plans using preparation + expected evaluations * median warm execution.
Its sample-agreement test does not certify future evaluations.

`structured_reference.prepare_ideal` expands bounded V2/V3 programs into an
independent exact/interval scalar reference. `native_certificate.certified_run`
checks the actual native output's six result vectors, may retry ordered mode,
and returns no accepted result if both fail. It is pointwise, assumes valid
ideal enclosure and Decimal endpoints, and is not an efficient runtime error
estimator or a formal IEEE proof.

New exact proof cases cover fixed-plan register lowering, canonical coefficient
fields, packed rows, abstract checked checkpoint replay and interval gates.
They do not yet prove the native text parser, full active/nonlinear lowering,
or the Rust implementation's indexing, SIMD or floating-point semantics.

## Round 13 extensions

V3 adds `gather SOURCE INDEX...`, `scatter SOURCE WIDTH INDEX...`,
`broadcast SOURCE WIDTH`, and `trisolve SOURCE N SIDE COEFFICIENT...`.
Indices are zero-based. Scatter index count equals source width and duplicate
indices add contributions in input order. Broadcast requires a scalar source.
Triangular solve coefficients are packed by rows (lower or upper); dimensions,
coefficient references and domain guards are checked. Nonzero pivots are
required. See parser and fixtures for the canonical spelling and limits.
These are additive V3 instructions. Scalar V2/V3 coefficient/unary semantics
also include stable sigmoid and softplus. Ordered remains default; mathematical
identities do not guarantee identical floating rounding.
