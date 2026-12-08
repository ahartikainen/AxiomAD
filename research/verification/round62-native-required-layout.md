# Round 62: exact required logical layout admission

## Scope and theorem boundary

The V4 bulk planner used to validate only the physical certificate produced by
its allocator. A certificate could be physically safe but omit a requested
register or change the width or lifetime. The new planner supplies the original
register-indexed `Option<LifetimeRequirement>` slice to the packer, independent
of the sorted work list. The packer proposes an allocation certificate and an
untrusted inverse register-to-entry map. The single native
`admit_required_layout` boundary checks the exact correspondence before invoking
Round 61's physical validator and register-to-span binder.

The native proofs concern the actual fresh Charon/Aeneas translation of
`research/runtime/rust/src/native_guards.rs`. The requirement checker is
allocation-free, linear in the number of registers and certificate entries,
and checks both directions. `requiredRow` checks absence or an in-bounds
entry with exactly the requested register, first event, last event and width.
`inverseRow` requires every entry to be indexed back to its own position.
Together these imply exact existence, uniqueness, and absence irrespective of
certificate ordering. The physical validator still checks chronological order,
nonempty spans, capacity and inclusive lifetime nonaliasing separately.

## New proofs

- `NativeV4Requirements.lean`: five public Rust contracts, with two private
  terminating loop proofs and a private machine-word equality lemma.
- `NativeV4RequiredAdmission.lean`: one direct Rust entry-point contract and
  eleven consequences including exact success, required slots, absent slots,
  live-slot disjointness and failure with untouched scratch. Two private lemmas
  assist the proofs.
- 118 native registrations (17 new), 35 algorithm bindings (6 new), 16 audited
  modules, 1,070 local declarations. Zero unexpected axioms. The 101 prior
  fingerprints and 29 bindings are protected by the append-only lock.

On an admitted layout, for each present requirement there is exactly one
certificate row with its requested lifetime and width; the returned slot has
that width, is nonempty and fits the scratch arena. Two distinct requested
registers whose inclusive lifetimes contain an event have disjoint returned
physical spans. Absent requirements preserve their original table slot, hence
remain absent when the caller initially uses `None`. Logical mismatch (including
wrong slot-table length) returns `None` and leaves both buffers untouched.
Physical rejection can leave scratch partially updated; callers discard it.

## Regression and integrity evidence

The small independent register oracle exercises 240,403 cases (including empty
and mismatched lengths) with arbitrary claimed inverse indices. A second test
checks separation between logical and physical failures and unchanged scratch
on a logical failure. The integration test checks a hand-derived forward and
reverse event schedule with active, inactive, disconnected and repeated operands
for both reuse modes. Mutation challenges target replacing the last event,
reversing the inverse index predicate, and skipping the inverse pass. The
mutations must fail their designated Lean theorem after successful extraction;
source-hash rejection alone is not sufficient. Validation outcomes and exact
commit/build details are in the accompanying validation archive.

## Costs and remaining work

The planner retains an additional dense logical requirement buffer and inverse
index buffer during each pack (O(register count); typically 32 + 16 bytes per
register on 64-bit Rust, up to 48 MB at one million registers). These buffers
are temporary and are not retained in the execution plan. The checker adds two
linear passes during preparation, no runtime workspace allocations or execution
kernel changes. No performance benchmark establishes the actual overhead yet.

The required layout is an input to the verified boundary. We have not proved
that the real graph's type/shape analysis, activity propagation, forward and
reverse primal reads, adjoint writes or export events generate all those
requirements. The Rust `pack` heap/free-list generator, sorting, resource
failure/termination, wrapper allocation/initialization and actual executor
consumption remain outside extraction. The checker is a safety gate for
successful results; it is not a proof that every valid graph can be packed.
The scalar multi-arena validator, IEEE arithmetic, AD execution, special
functions and optimization remain outstanding. No whole-operation L4 claim.
