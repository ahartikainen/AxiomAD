# Portable graph schema v1

The JSON envelope is data only. It can be decoded and executed by a precompiled
runtime without native compilation. This initial schema uses Lean's JSON
encoding of the `Op` constructors and is experimental; consumers should pin
schema and library versions until the interoperability contract stabilizes.

Example: `f(x)=x[0]*x[1]`.

```json
{
  "schemaVersion": 1,
  "graph": {
    "inputCount": 2,
    "instructions": [
      {"target": 2, "op": {"mul": {"a": 0, "b": 1}}}
    ],
    "outputs": [2]
  }
}
```

- Registers are zero-based. Inputs occupy `0..inputCount-1`.
- Every instruction writes the next register; operands must be earlier
  registers. Outputs may refer to input or computed registers, including the
  same register more than once. Empty inputs and outputs are legal.
- Op tags: `{"lit":{"c": integer}}`, `{"add":{"a":i,"b":j}}`,
  `{"mul":{"a":i,"b":j}}`, `{"neg":{"a":i}}`.
- `decode` rejects unsupported versions and structurally invalid graphs before
  returning a prepared graph. `valueAndJvp`, `valueAndVjp` check input/seed
  lengths. `valueAndGrad` requires exactly one output.
- Source equivalence certificates are not serialized yet. Loading valid
  bytecode establishes well-formedness, not correspondence to external source.
- Untrusted large JSON files can consume excessive resources; limits, a
  streaming/binary format and hardened loading are future work.

Export the demo with `lake exe axiomad-demo example.adir.json`.
