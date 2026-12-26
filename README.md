# Fidelity.PHG

This repository contains the [Clef library](src/Fidelity.PHG/Fidelity.PHG.fidproj) for the immutable program hypergraph. It defines the binary image (`FPHGIDX1`), adjacency index, scope changes and checked BAREWire storage used to publish compiler revisions.

The repository retains the name `Fidelity.PSG`. The native project and its [tests](tests/Fidelity.PHG.Tests/Fidelity.PHG.Tests.fidproj) use the name `Fidelity.PHG`.

## Specification & Proofs

- **Normative Specification:** [program-hypergraph.md](https://forge.brdpt.dev/FidelityFramework/clef-lang-spec/src/branch/main/spec/program-hypergraph.md) & [ffi-boundary.md](https://forge.brdpt.dev/FidelityFramework/clef-lang-spec/src/branch/main/spec/ffi-boundary.md)
- **Mechanized Proofs:** `ClefSpec.Phg.PhgInvariants`, `ClefSpec.Phg.PhgStorageAndDelta`, `ClefSpec.Boundary.FarscapeBoundary`
- **Agent Rules:** [`AGENTS.md`](AGENTS.md)

## Check the project

```sh
clef compile src/Fidelity.PHG/Fidelity.PHG.fidproj --check-only
```

The project check is separate from the extraction drift and Alex boundary gates. See [AGENTS.md](AGENTS.md) for the required gates. Running them requires a compatible specification checkout with the referenced verification runners.
