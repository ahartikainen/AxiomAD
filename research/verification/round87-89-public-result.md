# Rounds 87-89: composed conditional public result theorem

This round strengthens the verified arithmetic result boundary without
changing the official 567 theorem lock or promoting whole operation groups.
See `wire-refinement/README.md` for reproduction and the exact theorem names.

## New evidence

- Fresh production Rust descriptor extraction: public `Shape`, admitted
  `ArithmeticOp`, shape code, operation row code, and output split guard.
- Four descriptor theorem targets and fifteen public-result theorem targets.
- Exact agreement of the independent IEEE binary64 rational decoder and
  the numerical gate's real interpretation on all finite raw words.
- Request-specific per-coordinate certificate, prefix/suffix partition, and
  a theorem composing the actual production packet/receipt codecs and gate
  with the extracted result-release function under explicit delivery premises.
- Public `words()` accessors, finite/bit-roundtrip checks, exact output count
  check and integration regression comparing raw words to float getters.

## Strict L4 review

`round89-l4-audit.json` covers every operation group in `maturity.json`.
There are 11 groups with some certified result scope, including only scale
for the broader `linear` group. None meets the strict whole-group native
refinement definition. The remaining 28 groups have no such certified
result path in this round. There is no change to 39/39 reference L3 and
0/39 whole-group L4.

The full outer Rust typed descriptor mapping, packet construction and
receipt transport still need refinement. Authenticated deployment of the
Lean executable and compiled proof modules is a trusted installation
premise, not established by echo equality alone. A substituted verifier
can forge a receipt; a numerical checker is not a cryptographic signature.
Rust `f64::to_bits` and `from_bits` are trusted intrinsics. Exact admitted
raw words are available independently of the convenient float getters.
The composed theorem does not prove the actual `LeanVerifier::verify`
process or all public workspace callers correct. Nor does it prove total
acceptance for all finite inputs or unconditionally correct rounding of
an optimized native implementation.
