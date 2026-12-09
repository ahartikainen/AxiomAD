# AxiomAD: experimental unified Rust API (rounds 102–104)

The `axiomad` crate exposes a single owned, shape-checked real SSA graph, a
compiler facade and reusable workspaces. It depends only on the existing local
`axiomad-v2-research` crate. **It does not introduce another AD engine.** The
existing proof-bound Rust sources, Lean files and contract locks are unchanged.
The facade, its lowering and coordinate mapping are tested, not formally
refined; no whole-operation L4 promotions are claimed.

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
- Each plan selects one output node (scalar or, for V3, vector). Arbitrary
  multiple-output packing and arbitrary-rank tensors are future work.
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
| `StructuredV3 / Fast` (default) | Scalar/vector | Value, JVP, VJP; scalar gradient and HVP |
| `BulkV4 / Fast` | Scalar | Value, gradient, HVP |
| `BulkV4 / Checked` | Scalar | Value, gradient, HVP; existing local arithmetic checks |
| `BulkV4 / IntegerChecked` | Scalar | Value, gradient, HVP; verified integer candidates plus local checks |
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
V3 reverse and mixed calls reuse their native buffers. The V4 fast gradient
and mixed arenas are allocated lazily on the corresponding first call. The
first facade does not guarantee allocation-free public evaluation: result
vectors allocate, and V3's existing forward/JVP function builds its own
workspace. `value()` is a convenience call, not yet a dedicated primal-only
kernel: V3 runs its forward dual path and V4 runs its gradient path, so a
nonfinite derivative may also reject an otherwise finite value. V4 still lacks
a general JVP/VJP public interface here.

## Next implementation milestones

1. Dedicated primal and reusable forward/JVP execution; add a general V4
   seed/output interface without copying the executor.
2. General vector and multiple outputs, dense Jacobian/Hessian helpers with
   resource limits, common scalar elementary operations.
3. Typed discrete values and the existing typed V4 adapter, followed by tensor
   shapes, broadcasting and matrix operations.
4. Extend proof scope to the new typed graph validation, lowering, coordinate
   mapping and public result adapters. Keep the existing proof maturity ledger
   separate from implementation capability and tests.
