# Fidelity.PHG — Agent Rules Redirect

All normative architecture rules, language specifications, and mechanized Rocq proofs are governed centrally by:

- **Workspace Agent Rules:** [`../AGENTS.md`](../AGENTS.md)
- **Primary Specification:** [`../clef-lang-spec/spec/program-hypergraph.md`](../clef-lang-spec/spec/program-hypergraph.md)
- **Backing ClefSpec Proofs:** `ClefSpec.Phg.PhgInvariants, ClefSpec.Phg.PhgStorageAndDelta, ClefSpec.Boundary.FarscapeBoundary`
- **Central Verification & Fuzzing:** `& C:\wk\ClefWorkspace\clef-lang-spec\build.ps1 ci` and `build.ps1 runners run`

> Enforced mechanically by `build/Contract.targets` (`PHG001`–`PHG003`); `GeneratedBoundaryPlan.fs` is verified by `extraction-drift-gate`.
> Do **not** add competing architectural specs here or invoke ocq/coqc/coqdep/ocqchk directly; transpose proofs into clef-lang-spec per the clef-spec-proofs skill.