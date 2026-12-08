# Round 46: typed graph and numerical execution contracts

Round 46 adds a reference typed scalar SSA tape, derivative and numerical
contracts, a conservative access-lifetime extractor, and isolated machine
arithmetic probes. V3 production execution and its numerical policy are
unchanged. This is not a complete V4 executor or a Rust/LLVM refinement.

## Proof and test scope

| Module | New named theorems | Scope |
| --- | ---: | --- |
| TypedScalarGraph | 14 | Typed references, primal projection, seed-relative activity, local pullbacks |
| TypedGraphAdmission | 9 | Raw reference instruction admission, index and type checks |
| TypedGraphDerivatives | 14 | Classical derivatives of real registers along input curves; fixed discrete inputs; mixed derivatives |
| CertifiedJetArithmetic | 9 | Local error propagation for reported values, mixed jets and accumulation |
| FloatFormatCertificate | 11 | Exact rational finite-word arithmetic and cast error-bound checker for four formats |
| TypedGraphLiveness | 10 | Conservative reference forward/reverse access events, lifetime containment and arena nonaliasing |
| FloatSpecExecutionContracts (optional) | 19 | Logical Lean Float.Model and Float32.Model correspondence, format budgets, model arithmetic and sqrt |

The 67 ordinary theorems are registered in the main research DAG; the 19
optional theorems use the pinned FloatSpec audit runner. The latter establishes
correspondence with Lean's *logical* floating-point model, not machine code.
The model arithmetic provider rounds in a format unbounded above; finite
machine execution requires separate overflow guards. The compositional
mixed-jet language covers addition, multiplication and negation. Its
certificates are real-valued mathematical objects; the round-to-nearest
budget and executable rational checker are related by `budget_cast`.
The checker proves a bound, not that a word is the unique nearest-even result.
It is not a complete executable AD error-certificate producer.

Activity is relative to sound input seeds. The discrete-curve hypotheses
are essential for the differentiation statements. The reference tape is
scalar and not the native V3 instruction grammar. Local pullbacks are
not a proof of the complete reverse executor. The reference schedule's
lifetime theorem applies only to its extracted accesses and to layouts
accepted by the existing arena predicate. It does not cover native reverse
adjoints, alignment, checkpoint replay, concurrency, or zero allocations.

## Reproduction

Use the existing pinned Lean 4.36.0, Mathlib and FloatSpec setup from Round 45.
From the AxiomAD repository, with the version-specific Lean tools on PATH:

```bash
lake build AxiomAD
python3 scripts/run_research_audit.py \
    --mathlib ../mathlib4 --output ../axiomad-round46-audit \
    --case-filter round46 --jobs 2 --timeout 7200
python3 scripts/run_floatspec_contracts.py \
    --source ../FloatSpec --build ../floatspec-build \
    --mathlib ../mathlib4 --output ../axiomad-round46-floatspec \
    --timeout 7200
python3 scripts/test_float_trace.py
python3 scripts/test_research_audit.py
python3 scripts/test_mathlib_research.py
python3 scripts/test_floatspec_contracts.py
```

The optional runner validates exact pinned source hashes, recorded artifact
hashes and dependency revisions before rebuilding its AxiomAD modules. It
trusts the provenance of the external compiled cache; it does not rebuild
FloatSpec or prove the compiler correct. No new vendor patch is needed.

Generate the actual Rust arithmetic probe and check it independently:

```bash
REPO="$PWD"
(cd research/runtime/rust && cargo test --offline --quiet)
(cd research/runtime/rust && cargo run --offline --release --example float_trace) \
    > /tmp/axiomad-float-trace.csv
python3 scripts/check_float_trace.py /tmp/axiomad-float-trace.csv
```

To additionally execute the Lean local error-bound checker on that trace,
use the Mathlib Lake environment, with a temporary module directory:

```bash
BUILD=$(mktemp -d)
(cd ../mathlib4 && lake env bash -c '
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    lean -j1 -DwarningAsError=true --root="$2/research/mathlib/cases" \
      -o "$1/FloatFormatCertificate.olean" \
      "$2/research/mathlib/cases/FloatFormatCertificate.lean" &&
    lean -j1 -DwarningAsError=true --run \
      "$2/research/verification/CheckFloatTrace.lean" "$3"
' _ "$BUILD" "$REPO" /tmp/axiomad-float-trace.csv)
```

The Rust probe records finite operands (including both signed zeros,
subnormals, extreme finite numbers and deterministic pseudorandom words).
The independent Python oracle checks exact nearest-even arithmetic and
casts, signed zeros and exceptional classifications; it checks sqrt using
exact squared midpoints. NaN payload identity is not required. The Lean
checker separately checks finite arithmetic/cast local error contracts,
rejects exceptional cases, and counts sqrt rows as Python-only checks.
Neither checker binds an actual V3 execution trace to its inputs or graph.
A complete native proof would need to bind the source operation, operands,
result, floating-point environment and compiler/hardware semantics.

Measured results on the Round 46 Linux x86-64 environment (Rust 1.100.1):
17,080 probe rows, zero Python oracle mismatches; 13,211 finite rows accepted
by the Lean checker, 1,429 exceptional rows rejected, and 2,440 sqrt rows
checked by the Python oracle only. These are arithmetic tests, not timing
benchmarks. No native binary16 or bfloat16 code is introduced.

The initial `maturity.json` is a scoped inventory of 28 operation groups.
Its level is about reference evidence only; it is not a full-operation
native verification label. Some associations refer to historical proofs
not freshly rebuilt in this round. The existing corpus audit still reports
all registered operation associations separately. Do not equate either
registry with completed Stan compatibility.

## Next gates

Bind native instruction traces and inputs to the reference graph; verify
complete reverse and mixed execution; implement finite error providers
and domain contracts for transcendentals; verify a native arena schedule
including adjoints and replay. Retain the V3 backend as a comparison and
measure allocations, memory, speed and accuracy before enabling V4 by
default. The complete historical research DAG remains to be rebuilt.

## Final round validation

The fresh ordinary audit passed seven cases (82 registered theorems,
including 15 existing arena theorems). The fresh optional audit passed all
seven cases including the 19 execution-bridge theorems. Source hashes
were rechecked for every audited case. The core Lean build passed, as did
32 existing Rust tests, eight oracle/registry tests, four research-audit
tests, seven Mathlib harness tests and seven cache-admission tests. The
new Rust example passes rustfmt; crate-wide rustfmt reports formatting
issues in unchanged historical files. No such unrelated files were edited.
