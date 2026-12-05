# Fidelity.PSG

Immutable published Program Semantic Graph / Program HyperGraph (Fidelity.PHG) data contract, Struct-of-Arrays binary image (FPHGIDX1), CSR adjacency index, scope delta batch, and checked BAREWire boundary store.

## Specification & Proofs

- **Normative Specification:** [`../clef-lang-spec/spec/program-hypergraph.md`](../clef-lang-spec/spec/program-hypergraph.md) & [`../clef-lang-spec/spec/ffi-boundary.md`](../clef-lang-spec/spec/ffi-boundary.md)
- **Mechanized Proofs:** `ClefSpec.Phg.PhgInvariants`, `ClefSpec.Phg.PhgStorageAndDelta`, `ClefSpec.Boundary.FarscapeBoundary`
- **Agent Rules:** [`AGENTS.md`](AGENTS.md)

## Build & Verify

```powershell
dotnet build src/Fidelity.PSG/Fidelity.PSG.fsproj
& ..\clef-lang-spec\build.ps1 runners run --name extraction-drift-gate
& ..\clef-lang-spec\build.ps1 runners run --name clef-arena-diff-fuzzer
```