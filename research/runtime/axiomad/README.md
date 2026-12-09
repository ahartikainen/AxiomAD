# AxiomAD: experimental unified Rust API (rounds 102–107)

The `axiomad` crate exposes a single owned, shape-checked real SSA graph, a
compiler facade and reusable workspaces. It depends only on the existing local
`axiomad-v2-research` crate. **It does not introduce another AD engine.** The
existing native engines now expose reusable forward-only and general seeded
interfaces. The mathematical proof sources, extracted kernels and theorem
fingerprints are unchanged. Caller/source inventories were explicitly updated
for the four changed native files; this is a source review, not a new proof.
The new facade, planner admission and traversal adapters are tested, not
formally refined; no L4 promotions are claimed.

## Quick start

From the repository root, using Rust/Cargo (no Lean or Mathlib required for
ordinary AD):

```sh
cargo test --locked --offline --manifest-path research/runtime/axiomad/Cargo.toml
cargo run --locked --offline --manifest-path research/runtime/axiomad/Cargo.toml --example basic
```

For an external local Rust project:

```toml
[dependencies]
axiomad = { path = "../AxiomAD/research/runtime/axiomad" }
```

This crate is not published to crates.io. Its API is experimental.

```rust
use axiomad::prelude::*;

fn main() -> axiomad::Result<()> {
    let mut g = Graph::new();
    let x = g.variable(Shape::Scalar)?;
    let y = g.variable(Shape::Scalar)?;
    let xx = g.square(x)?;
    let ey = g.exp(y)?;
    let s = g.add(xx, ey)?;
    let z = g.log(s)?;

    let plan = g.compile(z)?;  // Ordered V3 backend, Fast policy
    let mut ws = plan.workspace()?;
    let result = ws.value_and_grad(&[2., 3.])?;
    let j = ws.jvp(&[2., 3.], &[1., 0.])?;
    let h = ws.hvp(&[2., 3.], &[1., 0.])?;
    println!("{result:?} {j:?} {h:?}");
    Ok(())
}
```

## Graph and coordinate contract

- Handles belong to their originating graph; mixing graphs is rejected.
- `variable(shape)` registers an active runtime input. `data(shape)` registers
  an inactive runtime input, not a compile-time constant. `constant(shape,
  values)` and `literal(value)` own immutable values in the graph and plan.
- Inputs can be declared anywhere in the graph. The compiler remaps them to
  the legacy input prefix without changing the order of runtime coordinates.
- The input array is flattened in **runtime input declaration order**,
  including inactive inputs. Directions and derivative results are compact,
  including only active inputs in declaration order. `Plan::inputs()` reports
  each shape, full offset and optional active offset. Dead active inputs still
  occupy their derivative coordinates. Constants never appear in these arrays.
- `Scalar` and `Vector(1)` are distinct. No implicit broadcasting occurs.
  `scale(scalar, x)` and `broadcast(scalar, width)` are explicit operations.
- Each ordinary plan selects one scalar or vector output node, on V3 or V4.
  The Lean-backed certified path remains scalar-only. A width-one vector is
  not a scalar objective. Packing distinct output nodes and arbitrary-rank
  tensors remain future work.
- The builder validates shapes, finite constants, indices, graph ownership
  and bounded resources; every backend still enforces its own tighter limits.
  All graph nodes, including dead branches, must be supported. Evaluation is
  eager, and invalid dead nodes may reject an evaluation. No algebraic graph
  rewrites are added by the facade.

## Explicit execution policies

```rust
use axiomad::prelude::*;
let mut g = Graph::new();
let x = g.variable(Shape::Scalar)?;
let y = g.square(x)?;
let p = g.compile_with(y, CompileOptions::bulk(ExecutionPolicy::IntegerChecked))?;
let r = p.workspace()?.hvp(&[2.], &[1.])?;
assert_eq!(r.gradient, vec![4.]);
assert_eq!(r.product, vec![2.]);
```

| Backend/policy | Output | Derivative interface |
|---|---|---|
| `StructuredV3 / Fast` (default) | Scalar/vector | Value, JVP, VJP, Jacobian; scalar gradient, HVP, Hessian |
| `BulkV4 / Fast` | Scalar/vector | Same ordinary methods; native arena traversal |
| `BulkV4 / Checked` | Scalar/vector | Same ordinary methods; existing local arithmetic checks |
| `BulkV4 / IntegerChecked` | Scalar/vector | Same ordinary methods; verified integer candidates plus local checks |
| `BulkV4 / Certified` | Scalar | Original certificate gradient/HVP result types; explicit Lean verifier and tolerance |

`Fast` does not mean unchecked acceptance of nonfinite inputs. V3 uses the
existing `Ordered` preparation policy, not `Reassociate`. V3 subtraction is
lowered to negation plus addition; scalar-vector scale to broadcast plus
multiply. Backend evaluation order and rejection behavior can differ. The
V3 adapter uses private, fixed literal lanes and zero directions for inactive
lanes; the underlying V3 mixed executor may nevertheless compute their
adjoints, which can cause conservative rejections.

The checked policies are *not* full-graph numerical certificates. A certified
plan is built using the existing `CertifiedPlan::prepare` and cannot produce an
ordinary workspace. Call `plan.certified_workspace(&verifier)?` with the
existing trusted pinned `LeanVerifier` installation, then call its `gradient`
or `hvp` with `AbsoluteTolerance`. This returns the original exact admitted
words and rational error radii; no evidence is dropped. It retains the
existing verifier-authenticity premise, resource bounds, and backend error
contract. No fallback from a selected backend/policy is permitted.

`Operation::ALL`, `Operation::info`, `Operation::supported(options)` and
`Plan::supports(method)` expose capability queries. Operation-level support
is not a guarantee of graph admission or numerical success. See the generated
[operation registry](operation-registry.csv). For example, V4 currently exposes
only scalar negation/square/reciprocal, and divide/FMA require packed input
vectors of length two/three. Ordinary exp/log/sigmoid/softplus are exposed via
V3. The current facade does not yet compose every operation in a single backend.

Regenerate the machine-readable registry from the code:

```sh
cargo run --quiet --locked --offline --manifest-path research/runtime/axiomad/Cargo.toml --example operation_registry
```

## Workspace behavior and limits

Plans own their data and are `Send + Sync`. One workspace per caller/thread is
recommended; results are owned copies and survive subsequent calls or failures.
V3 primal, forward dual, reverse and mixed calls reuse native buffers. V4
fast arenas are allocated lazily on first use; the checked workspace retains
its dual storage. Public results are owned copies, so the public interface
is not allocation-free. V4 retains the existing reverse-aware arena layout
in forward-only calls; a smaller primal-only storage plan is future work.

`value()` executes no reverse traversal. V3 uses the existing first-order
scalar forward kernel without slopes. For the facade's arithmetic operations,
V4 fast uses value-only kernels, and checked policies apply the original
certificate gate only to value words. For example, sqrt(0) is admitted for
values but not for derivatives. Other native special/statistical kernels may
retain derivative-domain checks or score computation. VJP/JVP still have
conservative derivative checks, especially in the checked local jet carrier.
The older native scalar-only `Plan::prepare` remains available; the facade
uses the opt-in `Plan::prepare_general` for ordinary scalar/vector outputs.
V4 reverse seeding writes the full output adjoint span in one sweep. It does
not evaluate one projected scalar graph per lane. The original scalar HVP and
gradient methods retain their unit seed and exact negation specialization.
New seeded methods use the general arena path, so signed-zero and last-bit
rounding behavior may differ from those specialized methods.

## Dense derivatives

```rust
use axiomad::prelude::*;
let mut g = Graph::new();
let x = g.variable(Shape::Vector(3))?;
let y = g.mul(x, x)?;
let s = g.sum(y)?;
let p = g.compile_with(y, CompileOptions::bulk(ExecutionPolicy::Fast))?;
let mut w = p.workspace()?;
let j = w.jacobian(&[1., 2., 3.])?;
assert_eq!(j.shape(), (3, 3));
assert_eq!(j.as_slice(), &[2.,0.,0., 0.,4.,0., 0.,0.,6.]);
let p = g.compile(s)?;
let h = p.workspace()?.hessian(&[1., 2., 3.])?;
assert_eq!(h.as_slice(), &[2.,0.,0., 0.,2.,0., 0.,0.,2.]);
# Ok::<(), axiomad::Error>(())
```

Both matrices are owned `DenseMatrix` values in row-major order. Jacobian
shape is `(output_len, active_len)`; Hessian shape is `(active_len, active_len)`
and requires a scalar objective. Jacobians use the smaller of the two basis
sweep counts (forward JVP columns or reverse VJP rows); Hessians use one HVP
per active coordinate. No finite differences or post-hoc symmetrization.
The hard limits are 1,000,000 matrix entries and 4,096 sweeps; use JVP/VJP/HVP
for larger problems. An empty active axis returns an appropriately shaped
empty matrix after primal validation. Any failed sweep rejects the entire
matrix. Dense derivatives are numerical, not independently certified global
error bounds.

## Next implementation milestones

1. Complete ordinary elementary scalar functions and ergonomic binary/ternary
   arithmetic builders (round 108).
2. Align backend operation support and explicitly document capability and
   numerical-domain differences (round 109).
3. Benchmark primal, seeded derivatives, dense matrices and memory reuse
   (round 110). General multiple-output packing and batching are follow-ups.
4. Typed discrete values, tensor shapes, broadcasting and matrix operations.
5. Extend proof scope to the new typed graph validation, lowering, general
   output seeding and public result adapters. Keep the proof maturity ledger
   separate from implementation capability and tests.
