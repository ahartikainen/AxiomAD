# Round 60A: continuous native refinement integrity

## Required policy

Native verification checks the **actual Rust source** in `native_guards.rs` by
fresh Charon extraction and Aeneas translation on every full audit. The new
`native-registry.json` is the authoritative set of extracted symbols and named
native contracts. Its caller list is lexical, not a proof of call reachability.
The native module DAG retains the reference model dependencies and the complete
kernel axiom audit (including local private/generated declarations).

`native-contracts.lock.json` locks 48 Round 59 native theorem registrations and
20 direct helper bindings. The initial lock was produced only after a complete
fresh 10-module audit, including the binary64 decoder bridge. The Lean auditor
serializes the kernel expression tree, erasing binder names and metadata. SHA-256
fingerprints include elaborated types, local definition bodies, reachable
inductive constructors and recursor metadata. Registered extracted function
bodies are excluded from **specification** fingerprints: they must instead be
proved again from fresh extraction. Their signatures remain locked. Unregistered
generated constants used by a specification remain locked. Referenced theorem
proof bodies are not locked; the proof dependency inventory is informational.
Universe names, private definition names and equivalent-but-different kernel
expressions may conservatively require review. The lock is not a decision
procedure for logical equivalence or theorem strength.

Mathlib, Lean, Aeneas, Charon and the extraction compiler are pinned external
trusted dependencies. The CI extractor archive is also pinned by SHA-256. The
current fingerprint closure covers the audited native modules and their local
reference dependencies, not all historical Mathlib/FloatSpec proofs or every
constant inside the external toolchains. No machine-code verification is claimed.

`native-scope.lock.json` hashes every tracked/unignored Rust crate input and
recognized repository/ancestor Cargo configurations. This detects unreviewed
source additions, deletions, edits, including caller edits. The guard caller
inventory detects changes to the set of files containing named calls. Neither
one proves the caller's control flow; bypasses within the same file can survive
lexical checks. A reviewed scope refresh is an acknowledgement, NOT evidence
that the changed Rust caller satisfies the theorem. Whole-loop correspondence
is still open. External system Cargo configuration and compiler/hardware
correctness remain trusted. The runtime crate has no external Cargo dependency.

## Developer workflow

1. Modify actual Rust or Lean proof scripts. Never edit generated Lean files.
2. If the Rust scope changes, inspect `git diff` and the caller inventory. Update
   the registry for any intentional caller-list change. Refresh the reviewed
   byte snapshot: `python scripts/native_integrity.py refresh-scope`.
3. Run the full native audit (paths point to the pinned offline tools):

```sh
python scripts/run_native_refinement.py --mathlib "$MATHLIB_HOME" \
  --aeneas "$AENEAS_HOME" --nightly "$CHARON_NIGHTLY_HOME" \
  --output /tmp/axiomad-native-report
```

4. To add a theorem, register it in the module DAG (and bind its extracted
   symbol if it is a direct helper contract). Run the same full audit with
   `--update-contract-lock`. This only appends contracts after successful
   compilation and audit; changing/removing an existing fingerprint is rejected.
   Do not regenerate the baseline by deleting the lock. A focused `--v4-only`
   run cannot update it. Intentional changes to established guarantees or tool
   pins need a separately reviewed migration of the protected baseline. Prefer
   preserving old guarantees while adding new stronger/versioned ones.
5. The GitHub workflow `Native refinement integrity` compares the PR against
   the base revision's lock, so regenerating a weaker lock within the PR is not
   an acceptable update. It then performs a fresh full extraction, proof check,
   mutations, Rust regression tests, and source/build provenance. It runs on
   pushes and PRs, without path filters or partial-audit inputs. Initial bootstrap
   against a branch without a lock requires review. The release manifest is an
   unsigned traceability record, not a compiler proof or cryptographic attestation.

## Required repository settings (owner action)

Enable a branch protection rule/ruleset for the default branch. Require both
`proof-integrity` and `native-refinement`, require review of protected proof,
workflow, script and Rust source files (CODEOWNERS is provided), dismiss stale
approvals, and disallow bypass/direct unreviewed pushes as appropriate. For a
single-maintainer repository, arrange another reviewer or an explicit protected
migration process. CI configuration and CODEOWNERS alone cannot turn these
settings on. In particular a malicious change to the verifier/workflow could
otherwise manufacture success. The policy targets accidental regressions and
reviewed changes; it is not a sandbox for adversarial Lean/Rust source code.

## Mutation challenges and provenance

`run_native_mutations.py` makes disposable checkouts of the actual source and
refreshes their scope snapshot to ensure the negative tests are rejected by a
proof, not by a stale hash. It challenges an off-by-one SSA reference, same-event
lifetime reuse and signed-add/subtract substitution; the positive comment-only
control must still pass the proof/contract gate. Extraction errors, unexpected
module errors and timeouts are not counted as mutation kills. The Lean fixture
also checks the effect of a weakened theorem, changed transitive specification
and extra false premise while preserving successful Lean elaboration.

`native_build_provenance.py` requires a clean checkout matching a complete
successful native report, registry, contract lock and scope. It runs an isolated
release Cargo build, records the actual compiler/target/features and hashes the
produced library and executable. This does not certify correctness of the
unrefined runtime paths or rustc/LLVM/machine code.
