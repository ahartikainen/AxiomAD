# Round 45: FloatSpec integration and typed numerical foundations

## External library provenance

The full Round 44 production build (WSL and Actions run 48004182013)
compiled all 67 FloatSpec modules. The patched source hashes agree across the
reports; the uploaded WSL cache contains 83 recorded artifacts. The local
re-audit loads the full cache and reports 13,398 declarations, 10,002 theorem
declarations, and no unexpected axioms. The six compatibility patches remain
unchanged. The source pin is `floatspec-round44-pin.json`.

The 14 unsafe declarations in the external library are generated
constructor-tag implementations (`ctorIdx._impl`), not handwritten unsafe
proofs. The auditor now records the names rather than merely their counts.
This does not establish correctness of the code generator, Rust compiler,
external machine instructions, or hardware. The existing external compiled
Lean caches and their build provenance remain trusted; checking their hashes
is an integrity check, not a reconstruction of source-to-object compilation.

## Proof boundaries

The ordinary research registry includes two new independent modules:

- `IntegerDiscreteContracts`: checked arithmetic with exact integer semantics,
  conversion, truncating quotient/remainder, wrapping residues, saturation,
  finite differences, and categorical bounds. No continuous integer derivative
  or Rust machine-integer implementation is asserted.
- `TypedArenaContracts`: an executable pairwise layout validator, half-open
  liveness, local index bounds, nonaliasing of simultaneously live cells,
  baseline sequential packing, and elimination of continuous adjoint storage
  for inactive and discrete domains. Each layout describes one typed arena in
  scalar slots, not byte offsets. The schedule must include all actual forward,
  reverse and replay uses. The validator does not derive that schedule, check
  alignment, or implement an optimized production allocator.

`FloatSpecContracts.lean` uses a separate theorem registry because FloatSpec
is an external optional verification dependency, not a requirement for the
ordinary AxiomAD library or research DAG. See its theorem statements and
premise audit for exact coverage. The permissive compatibility `Binary754`
representation (bias 1023) must not be used as if it alone established IEEE
representability. The proof-carrying model uses exponent limit 1024.

The generic round-to-nearest error contract uses

    u = 2^(-p)
    eta = 2^(2-emax-p)
    |round(x)-x| <= max(u*|x|, eta)

for precision `p > 0`, including the absolute error term for subnormals.
The rounding map is the FLT format unbounded above; finite model arithmetic
requires the explicit non-overflow branch. Format parameters `(p,emax)` are
(53,1024), (24,128), (11,16), and (8,128) for binary64, binary32, binary16, and
bfloat16 respectively. The format-specific rounding lemmas do not provide
native half-precision encodings or execution. A two-round bound is not an
assertion that double rounding is exact. Local addition and multiplication
propagation bounds do not yet constitute a whole-AD-graph certificate.

Rust/LLVM floating-point correspondence, transcendental accuracy, schedule
extraction, categorical marginalization, graph typing, precision selection,
and an actual contiguous Rust arena remain future work. No Rust execution
semantics or benchmarks are changed here. The decoder namespace uses exact
simp sets (the `preferSimp` style preference is scoped off there); strict
warning checking and the foundational axiom allowlist are retained. The
exponentiation evaluation threshold is raised only for the real-decoder
proof. No FloatSpec vendor linters or proof bodies are modified.

## Reproduction on WSL

After applying the AxiomAD patch, keep the already built FloatSpec source and
cache. From `~/axiomad-build/AxiomAD`, run:

```bash
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
python3 scripts/test_floatspec_contracts.py
python3 scripts/run_floatspec_contracts.py \
    --source ../FloatSpec \
    --build ../floatspec-build \
    --mathlib ../mathlib4 \
    --output ../axiomad-round45-audit \
    --timeout 7200
```

The contract runner validates the pinned source, full build report, recorded
artifact hashes, Lean version and Mathlib dependency revisions. It freshly
builds and audits AxiomAD's registered contract modules and rational decoder
in an isolated temporary directory. It does not rebuild FloatSpec or run the
whole historical research corpus. A separate full external re-audit can be
performed with the existing `build_floatspec_offline.py --audit` command,
which reuses the already validated build cache.

## Verified results

The fresh contract runner passed all four cases: the 17 existing rational
binary64 certificate theorems, 20 new integer/discrete theorems, 15 new
arena/activity theorems, and 22 new FloatSpec bridge/rounding theorems. It
inspected 353 local declarations (173 theorem declarations, including
private and generated helpers). No unexpected axiom or missing theorem
audit was found. All 57 newly registered/named theorem statements are
checked. The ordinary registry contains 2,081 named theorems across 274
cases; the optional FloatSpec registry adds 22, counted separately. The
full historical AxiomAD registry was not rebuilt.

The decoder bridge proves field and constructor agreement for every
64-bit word, finite classification and equality to an admitted exact
rational value. It constructs a valid proof-carrying binary64 value using
exponent limit 1024, with intentional NaN payload canonicalization in the
single-NaN carrier. Its finite/nonfinite classification and finite real
interpretation agree with the existing AxiomAD rational decoder. This is
not a claim about NaN payload preservation in that carrier or Rust
arithmetic. Five operation theorems apply FloatSpec's model correctness
results to addition, subtraction, multiplication, division and FMA under
their finite-domain and non-overflow hypotheses.

Validation: 13 external auditor tests and seven cache-admission regression
tests passed. No native runtime was changed or re-benchmarked.
