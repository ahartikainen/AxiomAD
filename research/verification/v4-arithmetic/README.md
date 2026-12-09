# Round 100: V4 integer arithmetic and local negation refinement

The production `v4_arithmetic.rs` module is extracted from the same source
that the checked V4 executor uses. The extraction extension must preserve all
previous native, rounded, and wide-rounded declaration blocks. The locked
contracts verify the new dispatch and two local negation kernels; they do not
promote the entire negation operation group to L4.

## Verified contracts

- `integer_candidate_spec`: the nine checked-scalar ABI tags implement the
  corresponding independent primitive postconditions. Invalid tags reject.
  The wide add/sub/FMA kernels replace the previous bounded candidates.
- `negation_node_refinement`: missing/nonfinite words reject, while finite
  value and direction words give the exact real value, directional
  derivative, local first derivative and its directional derivative. The
  signed-zero convention of the local score tangent is preserved.
- `negation_pull_spec`: the integer-checked reverse update computes two
  independently specified, finite, rounded subtractions or rejects. Both
  results are computed before the Rust caller writes its result.
- `pull_error_bound`: the absolute error of the reverse subtraction is
  bounded by the local rounding error plus the two operand error bounds.

The local kernels do not require a floating-point candidate provider or a
receipt. The ordinary checked workspace shares the direct forward negation
node; only the integer-checked workspace uses the specialized reverse
subtraction. The previous hardware/mixed reverse schedule is unchanged.
The specialized reverse schedule is not claimed to be bit-identical to
multiply-plus-add (in particular, signed zero can differ). Other nodes still
use the existing independent finite candidate checker, which can reject
some wide-alignment results even with the new candidate provider.

## Audit

With the repository's pinned Mathlib, Aeneas, Charon and Rust nightly:

```sh
python scripts/run_rounded_arithmetic.py --mathlib /path/to/mathlib4 \
  --aeneas /path/to/aeneas --nightly /path/to/nightly \
  --output /tmp/axiomad-round100-audit --timeout 600 --wide --v4
```

The ordinary audit verifies `contracts.lock.json`; it must not regenerate it.
The full driver is wired into the existing native-refinement CI workflow.
The round-100 validation used a fresh extraction and fresh audits of the four
new modules, with source-matched earlier rounded dependency audit records.
The complete clean CI workflow was not rerun.

## Remaining full-group negation obligations

1. Typed public graph to prepared-plan lowering, including input and literal
   mapping, activity and output selection.
2. Actual evaluator initialization, node/span dispatch, valid arena access,
   lifetime/reuse correspondence, reverse accumulation order and output reads.
3. A global derivative and numerical error theorem for the actual executed
   schedule, including arbitrary admissible graph contexts and the public
   result/error behavior.
4. Account for the trusted float bit-reinterpretation boundary and the scope
   of supported native backends. The raw integer kernels avoid that boundary,
   but the public workspace still exposes floating-point inputs and outputs.

Caller source hashes in the lock are review/change-detection bindings, not
proofs of those callers. Differential DAG and mixed-graph tests are regression
evidence, not a substitute for the missing whole-executor refinement.
