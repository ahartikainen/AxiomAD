# Rounds 93-96: integer nearest-even primitive refinement

The raw-word kernels in `research/runtime/rust/src/rounded_arithmetic.rs` generate
binary64 words using integer midpoint comparisons. The proof uses the entire
nonnegative finite magnitude lattice plus the virtual 2^1024 successor of the
largest finite word. The virtual index is returned as the infinity encoding.
Midpoint ties choose the even significand. The sign is applied after rounding.
The square-root search compares squares of nonnegative midpoint boundaries.

The 27 locked targets include the extracted search termination and cut theorem,
global nearest-even criteria and the six public word-operation specifications.
Multiplication, division (nonzero divisor), and square root (nonnegative input,
including negative zero) cover their stated finite input domains. Addition,
subtraction and FMA use bounded coefficient alignment: acceptance implies
correct rounding, but they can reject otherwise valid finite inputs. FMA
combines the exact product and addend before rounding. Nonfinite inputs and
invalid domains are rejected. This is not a full IEEE exception/NaN specification.

`Plan::integer_checked_workspace()` opts into these candidates inside the V4
scalar-lane evaluator, retaining the existing finite-word certificate gate.
The default hardware candidate provider is unchanged. Overflow words and
unsupported operations cannot pass the existing finite gate. Runtime cost of
the integer search is not benchmarked here. The dispatch, whole AD schedule and
public caller are not extracted by this proof. No rounded AD jet or whole-group
L4 promotion is made. The seven previous scoped L4 paths are retained.

Reproduce the fresh extraction/lock audit (use the pinned existing tools):

```sh
python3 scripts/run_rounded_arithmetic.py --mathlib /path/to/mathlib4 \
  --aeneas /path/to/aeneas --nightly /path/to/nightly \
  --output /path/to/new-audit --timeout 600
```

The output path must not exist. The new lock was constructed from freshly
audited new modules and previously audited, source-hash-matched dependency
records. The new modules and dependencies also compiled from source. The
complete fresh driver and GitHub Actions remain to be exercised end-to-end.
The existing native, wire, exact-negation and exact-arithmetic locks are not
updated. See `../round96-l4-audit.json` for the whole-group decisions.
