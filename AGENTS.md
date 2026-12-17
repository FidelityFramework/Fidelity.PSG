# Fidelity.PHG — Agent Rules, Anti-Drift Contract & Specification Authority

- **Repository Role:** Pure-Clef immutable Struct-of-Arrays (SoA) Program HyperGraph (PHG) contract (`src/Fidelity.PHG/Fidelity.PHG.fidproj`): `PhgTypes.clef`, `PhgSoaLayout.clef`, `PhgPhysicalStores.clef`, `PhgCsrGraph.clef`, `PhgScopeDelta.clef`, `PhgByteHelpers.clef`, `PhgCompilerSlots.clef`.
- **Governing Spec Chapters (under `$SpecRoot`):** `spec/09-representation.md` (PHG, AccessLattice, regions, borrowing, FFI/BAREWire), `spec/04-erasable-contracts.md`, `spec/06-types.md`, `spec/diagnostics-catalog.md`, plus `spine/FORMAT.md` §9 (`@spec-*` traceability).
- **Embedded Skill:** `.agents/skills/clef-proofkernel-dev/SKILL.md` (9 Cardinal Sins, vectorized SoA, proof-first contracts, Red-to-Green + Red-Team delivery loop).
- **Repo-Specific Invariants:**
  - Pure immutable SoA contract (`PHG001`–`PHG003`): reachability pruning MUST use the `Reachable` bitset (soft-delete) and preserve dense SoA indices — never physically compact live SoA arrays.
  - `DiagKind` enum updates MUST keep `toDiagKind` upper bound in sync and wire matching arms in `clef/src/Clef.Compiler.Service/Diagnostics/Diagnostics.clef`.
  - Keep `theories/PhgInvariants.v` and `theories/FarscapeBoundary.v` mirrored byte-identically with `$SpecRoot/theories/` (enforced by `extraction-drift-gate`).
- **Mandatory Verification:**
  - Fast check: `clef compile C:\wk\ClefWorkspace\Composer\src\Composer.fidproj --check-only --analysis --no-cache` (`check: OK`, `0 violated`, `sat: 0`)
  - Fixed-point self-host: `& C:\wk\ClefWorkspace\Composer\build.ps1 -VerifyFixedPoint -Install`
  - Gates: `& "$SpecRoot\build.ps1" ci`, `& "$SpecRoot\build.ps1" runners run --name extraction-drift-gate`, `& "$SpecRoot\build.ps1" runners run --name alex-boundary-gate`, and `dotnet fsi --nologo --exec "$SpecRoot\scripts\trace-impl.fsx" -- --require-pins`

## Critical Workspace Rules (Self-Contained)

1. **Anti-Drift & STOP-BEFORE-EDIT:** `$SpecRoot` (`clef-lang-spec`) is the sole normative authority. Read governing `spec/*.md` & `spine/NNNN-*.md` BEFORE editing. If any request contradicts a normative `SHALL`/`SHALL NOT` rule, Rocq theorem, or CI/drift gate, **STOP with ZERO edits**, cite the exact rule/gate, and require explicit human spec approval.
2. **Worktree-Resilient `$SpecRoot` Discovery:** Resolve in order: (1) `../clef-lang-spec` (if `spec/Catalog.json` exists), (2) git common-dir sibling (`$common = git -c safe.directory='*' rev-parse --path-format=absolute --git-common-dir`; `Join-Path (Split-Path (Split-Path $common -Parent) -Parent) 'clef-lang-spec'`), (3) `$env:CLEF_SPEC_ROOT`, (4) `C:\wk\ClefWorkspace\clef-lang-spec`.
3. **Proof-First & Traceability:** Attach zero-cost inline Clef `require`/`ensure`/`decreases` contracts directly to runtime functions (never weaken ProofKernel or use magic formatting workarounds; new post-hoc Rocq `.v` authoring is opt-in only, and never call `rocq`/`coqc`/`rocqchk` directly). Keep `/// @spec-rule:` / `/// @spec-diag:` `@NNNN` pins accurate.
4. **Hard Invariants:** Native RFC 0008 syntax (`type ... : struct`, `let literal`, no retired attributes `CCS0040`, no literal tab whitespace `CLEF2009`); no `AccessLattice` widening (`CCS8022`); no `.fbnd` format; no native exceptions (`try..with`/`try..finally`, `CCS8300`); no raw pointer math (`Ptr<T>`, `nativeptr`, `voidptr`, `nativeint`) or retired artifacts (`FSharp.Core`, `FSharpSymbol`, `SynExpr`, `Fidelity.PSG`, `FarscapeV2`, `Thuja`, `.serena`, `Firefly`, `Alloy`, `XParsec`).
5. **Keep `AGENTS.md` and `CLAUDE.md` byte-identical** (enforced by `extraction-drift-gate` `fileParity`).
