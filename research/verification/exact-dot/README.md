# Round 109: ordered exact raw-word bilinear dot product

The public Rust module `exact_dot` operates on a slice of `DotLane`
records. Each record contains two binary64 operand words and their two
independent direction words. The input layout makes the four extents agree
by construction. There is no allocation in either native API.

`exact_dot_jet(lanes)` returns `(value, tangent)`. It evaluates one local
multiplication jet per lane, in input order, and accumulates its primal and
tangent using the exact addition jet, starting at positive zero. It rejects
if any local multiplication jet or either accumulation prefix violates the
previously proved bounded exact-only arithmetic policy. The empty dot is
`(+0,+0)`. Even finite inputs may reject; representability of the final
answer alone is insufficient. Neither reassociation nor general rounding is
used.

`exact_dot_coordinate(lanes, i)` checks its index and returns the local
multiplication jet. The `gradient_a` / `gradient_b` and `hvp_a` / `hvp_b`
fields give the two corresponding dot-product coordinates. This query has
local admission: it may succeed when the full dot fails at a different lane
or prefix. Its local mathematical model extends undecodable words at other
coordinates by zero; those coordinates are not certified finite by a local
query. A successful whole-dot request proves finiteness of **all** four
fields in all lanes and guarantees that every in-bounds coordinate query
succeeds with the corresponding classical derivative and HVP. Out-of-bounds
queries reject. The dot's scalar JVP is the sum of the two product-rule terms
per lane; its full gradient is `(y,x)` and its HVP is `(dy,dx)`.

The independent specification uses a recursive relational prefix policy
composed from locked exact arithmetic policies. The rational semantic model
uses finite sums, independently of the loop. The classical real model is a
finite sum of products. `dot_jet_complete` proves total unique admission,
rejection, finite input words and exact primal/JVP and coordinate results.
`coordinate_complete` proves the complete separate coordinate API. The loop
termination measure is the number of unconsumed lanes.

Trust boundary: pinned Lean, Mathlib, Charon and Aeneas semantics, and the
Rust compiler/integer machine semantics. This is a raw-word scope; no
floating-point candidates or trusted hardware float conversion are required.
The ordinary V3/V4 executors, general rounded dot products, shape lowering,
shared or aliased graph coordinates, SIMD, FFI and general matrix or tensor
operations are excluded. The whole `linear` group remains L3, not L4.

## Reproduction

```sh
python3 scripts/run_exact_arithmetic.py \
  --mathlib /path/to/mathlib4 --aeneas /path/to/aeneas \
  --nightly /path/to/rust-nightly --output /tmp/axiomad-exact-dot \
  --timeout 600 --sum --dot
(cd research/runtime/rust && cargo test --locked --offline)
```

The dot audit first checks the previous exact arithmetic and sum locks.
It preserves earlier extraction declarations, compares the fresh dot
extraction with the reviewed snapshot, audits every new target and its
proof dependency closure, verifies the absence of extra premises on both
public contracts, and checks the new lock. `--bootstrap-dot-lock` creates a
missing lock only; existing locks cannot be overwritten by this option.
