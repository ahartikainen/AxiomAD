# Round 34 development stages

The stage numbers are retained from rounds 32 and 33. Mathematical reference
coverage, numerical acceptance, and universal native refinement are different
claims; passing numerical samples never closes a universal implementation gate.

| Stage | Status after round 34 | Next completion gate |
|---|---|---|
| 1. Gamma, beta and numerical proofs | Partial. Adaptive gamma point jets from round 33; beta CDF and inverse-beta probability jets now have soundness and eventual tolerance acceptance for positive rational shapes and interior rational probabilities. | Adaptive incomplete gamma/beta **joint** value/shape/threshold jets and active-shape inverse-beta derivatives; remaining exceptional and endpoint contracts. |
| 2. Seven native unary primitives | Partial; prior reference and per-call checks preserved. | Establish a pinned Rust-to-reference refinement for supported scalar code and numerical contracts for primitive floating-point and transcendental implementations; explicit domains and rejection semantics. |
| 3. Eight structured native instructions | Started; new arbitrary typed scalar tape, raw index checks, and complete trace admission. | Verified lowering of real V3 representations, coefficient graphs, storage formats, shapes, indexing, and triangular-system semantics. |
| 4. Native reverse and mixed-mode executor | Started; independent compositional checker now operates on a typed tape. | Actual executor correspondence, workspace aliasing/replay, schedule correctness, and trusted extraction or independently checked model/input binding. |
| 5. Portable IR/parser/compiler | Partial historical work. | Connect production IR and parser to the typed tape, and verify transformations. |
| 6. End-to-end floating point | Partial local/graph result certificates. | Pin and verify the numerical implementation and error propagation, including exceptional values. |
| 7. Fused normal kernel/HVP | Partial. | Native fused lowering, HVP and machine-level admission. |
| 8. Sufficient statistics/QR | Partial. | Verified construction, numerical admission and native integration. |
| 9. Native probability kernels | Open beyond existing prototype. | Add operations alongside their contracts. |
| 10. Optimized Stan comparison | Historical baseline. | New matched comparison after runtime changes. |
| 11. Serial/SIMD/multicore/GPU optimization | Partial existing implementation. | Verify and benchmark implementation changes. |
