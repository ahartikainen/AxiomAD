# Unified mathematical compiler: contract and integration gates

This research layer is executable over a field with decidable equality
(e.g. exact rationals). Real calculus theorems use mathematical reals and a
supplied equality decision. This is not a machine-real representation or an
IEEE 754 contract. The dependency-free AxiomAD production library is unchanged.

## Source and prepared interface

`UnifiedOperatorDAG.Source K Γ n` is a shape-indexed pure program with input
vector lengths `Γ` and one output vector of length `n`. Each instruction
applies a rectangular coefficient matrix or adds two equally sized vectors.
References select previously bound registers and can be reused. Shape errors,
forward references and cycles are excluded by construction. Coefficients are
finite expressions of literals, fixed-data addresses, active-parameter
addresses, addition, multiplication and negation. The caller supplies total
maps `Nat → K`; there is not yet a checked external model/address loader.

`UnifiedCompiler.compile budget workWeight storageWeight data program`
prepares an executable for one fixed-data map. `value`, `jet` and
`valueAndVjp` reuse it with arbitrary active parameters and input vectors.
The last operation takes an output cotangent and returns the primal output,
input-vector cotangents and a sparse list of parameter contributions. Repeated
addresses are additive, not overwritten. `MixedPullback.atParam` computes a
coordinate by summing contributions. A new fixed-data map requires compiling
again; active evaluations share the fixed preparation, not cached active values.

A fully fixed subexpression is evaluated at preparation. For each matrix,
entries that have become literals are separated from the active residual.
The fixed entries use the existing certified finite candidate search and
its dense fallback. The active residual is stored by rows and by columns.
An entry that is still active remains a whole residual expression; the
compiler does not extract every additive constant from mixed entries.
Candidate selection uses the existing per-matrix modeled work/storage score,
not global optimality or measured runtime. Approximate plans are not enabled.

## Proof chain

| Module | Contract |
|---|---|
| `MixedOperatorKernel` | Fixed/residual forward and transpose actions; value and second-order jet preservation |
| `UnifiedOperatorDAG` | Typed register execution; dense source equivalence of prepared primal and jets |
| `UnifiedDAGCalculus` | Prepared output component has the specified first derivative and derivative of the first derivative, along valid input curves |
| `UnifiedDAGSchedule` | Backward liveness, safe optional slots, dead instruction skipping and executed-instruction count bound |
| `MixedOperatorPullback` | Expression tapes and sparse parameter contributions; exact joint tangent/cotangent pairing |
| `UnifiedDAGReverse` | Reverse accumulation of every shared consumer; output equality and whole-program pairing |
| `UnifiedCompiler` | Total scheduled API, equivalence to source, agreement with reverse primal, adjoint identity and classical calculus of scheduled outputs and weighted reverse outputs |

For prepared `f(x,v)` and seed `w`, the paired pullback obeys
`<w, Df(x,v)[dx,dv]> = <parameter_contributions, dx> + <input_cotangents, dv>`.
The calculus results use admissible twice differentiable input curves; jets
store actual second derivatives, not Taylor coefficients divided by two.
Straight-line curves yield second directional derivatives, not a full Hessian
or a general mixed-mode Hessian-vector product. Arbitrary curves include the
input acceleration terms. Exact reference equivalence is independent of the
cost model. No optimization may be licensed by numerical fixtures alone.

The scheduled primal/jet path computes liveness once and skips unused vector
instructions, clearing unused vector values without losing the requested
output. It retains typed slot structure (including empty slots). Preparation
can still construct dead kernels. The reverse path currently executes the
full prepared program and retains a full logical tape, with coefficient tapes
created for residual pullbacks; it is not checkpointed or liveness scheduled.
Repeated explicit registers share their primal computation, but there is no
automatic cross-node CSE, general fusion or peak-byte guarantee yet.

## Reproduction and regression gates

Use the pinned Lean and Mathlib versions and their official selected-module
cache. Build `AxiomAD` with `lake --no-cache --wfail build AxiomAD`, then run:

```sh
python3 scripts/test_mathlib_research.py
python3 scripts/run_mathlib_research.py --mathlib /path/to/mathlib4 \
  --output /tmp/axiomad-round9 --case-filter round9-
```

The harness rebuilds every declared transitive source dependency in a private
workspace; it checks warnings as errors, runs the executable fixtures and
queries the kernel axioms of every registered theorem. Save `results.json`,
source hashes and logs with each tested revision. Use the existing GitHub
workflow for the combined suite, including earlier independent contracts.
The integrated rational fixtures cover 128 generated evaluations, 384
parameter-coordinate comparisons against dense jets, 32 prepared programs,
rectangular and empty dimensions, repeated consumers, multiple inputs,
changed active values, fixed-data re-preparation and skipped dead operations.
These are regression checks, not performance or floating-point evidence.

## Persistent next gates

1. Generalize exact source operations while preserving the full proof chain.
   Add scalar/elementwise nonlinear primitives with explicit real domains,
   reductions and shape-safe matrix compositions; test invalid domains as
   well as successful cases. Do not silently use totalized real log or inverse
   as an IEEE or Stan contract.
2. Add verified global DAG rewrites, structural CSE and fusion across nodes,
   and a dependency-aware cost model. Compare operation counts, allocation
   counts and retained storage against the dense reference. Require whole-
   program primal, first/second jet and pullback preservation for each pass.
3. Lower typed registers and reverse tapes to efficient buffers; verify
   liveness including reverse needs, and add mixed-mode HVPs for active
   coefficients. Benchmark candidate preparation separately from repeated
   execution and verify reuse across changing active values.
4. Extend numerical policies with independently verified rounding and domain
   contracts, controlled approximation and error budgets for both primal and
   derivative outputs. Retain the exact reference and fail or fall back on
   unsupported policies. Conditioning and exceptional values require separate
   evidence.
5. Define a checked portable IR serialization and Rust runtime correspondence;
   then translate representative PosteriorDB models (Stan overload semantics,
   control flow, support and normalization included). Only enable a production
   transformation when its mathematical, numerical and lowering obligations
   are met. Measure complete-model performance rather than infer speedup from
   theorem counts.

Each increment should preserve prior proof statements where possible, pass
strict local audits and executable regression cases, and be independently
verified by the complete CI suite. Record unresolved conditions and any proof
changes rather than weakening the contract to make CI pass.

## Round 10: nonlinear compiler extension

The original interface above remains the verified polynomial/matrix compiler.
The V2 extension builds on its typed DAG and prepared kernels. It adds unary
negation, square, exp, log and reciprocal; vector sum, copy and addition;
checked domains; global syntactic CSE for supported instructions; and a
reverse/mixed-reverse interpreter. Guard-aware scheduling checks every original
partial operation even if its value is dead. Identical instruction reuse does
not change the success/failure of the checked domain test. Opaque matrix
kernels are not merged by CSE. All mathematical correctness is exact-real
and the classical derivative results assume the stated valid input curves.

| Module | Contract |
|---|---|
| `CompilerScalarLaws` | Exact first and second scalar calculus and local differentiated pullbacks |
| `CompilerNonlinearDAG` | Typed extension, checked evaluation and source preparation |
| `CompilerCSE` | Exact syntactic reuse, successful value and domain preservation |
| `CompilerMatrixTangents` | Derivative of the actual mixed-matrix pullback |
| `CompilerReverse` | Whole-program pairing, reverse projection, replay equivalence |
| `CompilerCalculus` | Classical derivatives of prepared nonlinear outputs |
| `CompilerMixedCalculus` | Derivative of the actual reverse executor's input and parameter pullbacks |
| `CompilerNumerical` | Real interval rules and error/tolerance certificates |
| `CompilerSchedule` | Guard-aware liveness and checked integrated API |
| `CompilerPortable` | Checked typed loader, bounded shape/address checks and rational fixture |

The portable V2 loader and independent Python/Rust experimental runtimes are
explained in `../runtime/README.md`. The latter two scalar lowerings are not
proved refinements of the Lean implementation. Exact interval theorems require
certified endpoints; they do not prove machine arithmetic. The Python block
checkpoint implementation has regression tests and logical-storage counters;
it is not the same implementation as the formally verified Lean prefix replay.
The source-specific Stan model study covers only three allowlisted models.

### Durable integration gates for the next iteration

1. Keep all earlier exact semantics and calculus theorems passing; test domain
   rejection as well as successful outputs.
2. Prove neighborhood/domain conditions, stronger global sharing and structured
   fusion on the actual typed graph rather than enabling unsafe algebraic
   reassociation. Extend special functions and matrix/solver kernels with
   derivative and numerical contracts.
3. Establish an actual refinement proof for the portable lowering and the
   native executor. Carry shape, structure and data lifetimes into native plans;
   add bounded-memory checkpointing, native allocation tests and certified
   floating-point/error policies. Do not advertise machine-code verification
   until the proof covers it.
4. Extend source-specific models to a real stanc MIR importer with explicit
   Stan semantics and constraints. Test log-target differences and derivatives
   against actual Stan Math execution, then all supported PosteriorDB models.
5. Benchmark native implementations only after the native CI and numerical
   checks pass; report preparation, repeated evaluation, peak storage, error,
   model dimensions and toolchain separately.

The `Portable V2 runtime` workflow adds Python and native differential checks
without replacing the existing `Mathlib research` workflow. The production
library remains independent of Mathlib and the experimental runtimes.

## Round 11: structured native boundary

`StructuredWire` verifies exact fixed operator lowering into vector actions,
including rank and Kronecker factorized contractions. `StructuredAD` verifies
axis-action pairing and differentiated coefficient/input pullbacks. The Lean
wire export is tested against the new V3 native executor. This establishes
partial formal correspondence plus independent differential tests, not a full
parser or Rust refinement. The core library and earlier research cases are
unchanged. Current roadmap and proof obligations are tracked in the root
`ROADMAP.md`, `STATUS.md` and `VERIFICATION.md`.
