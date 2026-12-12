# Rounded scalar SSA closure and evidence review

The 77 results from integration-04 (run 48976591677) are retained in the
historical receipt. This batch freshly replays those winning candidates under
one locked `rounded-classical` support profile. It uses the official round-150
runner, which itself replays round 149 and the native arithmetic extraction
chain. The old graph profile is unchanged. No historical `.olean` is imported.
The profile addition deliberately changes the verification-context fingerprint;
the old master and integration receipts remain historical evidence only.

Thirteen additional candidates address four connected scalar gaps:

* finite input admission and exact input trace length/prefix;
* independent forward and reverse reference shapes, guarded trace/edge lengths,
  and the final AD trace/adjoint shape;
* explicit forward/reverse success and rejection decomposition, invalid graph
  and nonfinite input rejection, and consistency of the two public APIs;
* one premise-free public contract for each entry point combining exact rounded
  result/rejection equality with the round-150 classical derivatives, local
  real domain, and rigorous output error radii.

After all 90 Lean targets pass, the command verifier re-reads the winning
sources, log hashes, kernel declarations, dependency identities and fresh
classical support lock/report. It checks the public theorem binders and
references, and packages the exact winning Lean source modules with a
candidate-only scope review. The report and source modules are included in
the combined artifact. Its status is not a native certificate: the command
check is not a theorem and cannot modify official locks or maturity entries.

The scope is the bounded binary64 scalar SSA Rust path, nine opcodes and the
final-position seed. Rejection means rejection by the reviewed bounded
rounded policy; it is not a promise to accept all finite inputs. Other
runtime dispatch, arbitrary output selection, structured operations,
additional opcodes, FFI/Python/importer, allocator failure, compiler/ISA
correctness, and whole-library L4 remain outside this candidate scope.

After successful fresh verification, the next integration step is to review
and register the actual winning sources in a standard native audit stage,
then establish a new append-only contract lock. Historical locks are retained.
