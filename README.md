# Fidelity.PHG

This repository contains the [Clef library](src/Fidelity.PHG/Fidelity.PHG.fidproj) for the immutable Program HyperGraph (Fidelity.PHG) data contract, Struct-of-Arrays binary image (`FPHGIDX4` Schema v2), CSR adjacency index, scope delta batch, frozen `FormSoA` / `CertBufSoA` stores, and checked BAREWire boundary store used to publish compiler revisions.

The repository retains the name `Fidelity.PSG`. The native project and its [tests](tests/Fidelity.PHG.Tests/Fidelity.PHG.Tests.fidproj) use the name `Fidelity.PHG`.

## Specification & Proofs

- **Normative Specification:** [program-hypergraph.md](https://forge.brdpt.dev/FidelityFramework/clef-lang-spec/src/branch/main/spec/program-hypergraph.md) & [ffi-boundary.md](https://forge.brdpt.dev/FidelityFramework/clef-lang-spec/src/branch/main/spec/ffi-boundary.md) (see also [`../clef-lang-spec/spec/09-representation.md`](../clef-lang-spec/spec/09-representation.md), [`../clef-lang-spec/spec/04-erasable-contracts.md`](../clef-lang-spec/spec/04-erasable-contracts.md), [`../clef-lang-spec/spec/06-types.md`](../clef-lang-spec/spec/06-types.md), & [`../clef-lang-spec/spec/diagnostics-catalog.md`](../clef-lang-spec/spec/diagnostics-catalog.md))
- **Mechanized Proofs:** `ClefSpec.Phg.PhgInvariants`, `ClefSpec.Phg.PhgStorageAndDelta`, `ClefSpec.Phg.SaturationInvariants`, `ClefSpec.Boundary.FarscapeBoundary`
- **Agent Rules:** [`AGENTS.md`](AGENTS.md)

## Check the project

```sh
clef compile src/Fidelity.PHG/Fidelity.PHG.fidproj --check-only --analysis --no-cache
clef compile tests/Fidelity.PHG.Tests/Fidelity.PHG.Tests.fidproj --no-cache -o tests/Fidelity.PHG.Tests/bin/Fidelity.PHG.Tests.exe
```

The project check is separate from the extraction drift and Alex boundary gates (`extraction-drift-gate`, `alex-boundary-gate`). See [AGENTS.md](AGENTS.md) for the required gates. Running them requires a compatible specification checkout with the referenced verification runners.
