module Fidelity.PHG.PhgIntegrity

open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypes

/// Summary report returned when a Fidelity.PHG passes all O(N) integrity invariants.
[<Struct>]
type PhgIntegrityReport =
    val NodeCount: int
    val EdgeCount: int
    val StructuralEdges: int
    val ReferenceEdges: int
    val RootCount: int
    val ScopeBoundaryCount: int
    new(nodeCount, edgeCount, structuralEdges, referenceEdges, rootCount, scopeBoundaryCount) =
        { NodeCount = nodeCount
          EdgeCount = edgeCount
          StructuralEdges = structuralEdges
          ReferenceEdges = referenceEdges
          RootCount = rootCount
          ScopeBoundaryCount = scopeBoundaryCount }

/// Verify all Fidelity.PHG structural, incidence, postorder, scope-owner, and lexical-reference invariants in O(N + E):
///   1. Filing & Parent acyclicity: every node `i` has `Parent[i] = -1` or `i < Parent[i] < N`.
///   2. Closure & Incidence: every edge target and every edge source is in `[0 .. N-1]`.
///   3. Structural Postorder (PhgInvariants.phg_integrity_exact): every Structural edge has `src < target` and `Parent[src] = target`.
///   4. Reverse-Postorder Scope Consistency (PhgInvariants.reverse_postorder_scope_exact):
///        `ScopeOwner[i] = i` when `Parent[i] = -1`, else `Parent[i]` if `isScopeKind(Parent[i])` else `ScopeOwner[Parent[i]]`.
///   5. Reference Consistency: every Reference edge has `RefTarget[src] = target` and `0 <= target < N`.
let check (a: ParseArena) (g: PhgGraph) : Result<PhgIntegrityReport, string> =
    let n = g.SyntaxNodeCount
    if n <> a.NodeCount then
        Error $"SyntaxNodeCount mismatch: graph={n} arena={a.NodeCount}"
    elif n = 0 then
        if g.EdgeCount = 0 then Ok (PhgIntegrityReport(0, 0, 0, 0, 0, 0))
        else Error $"Empty graph has {g.EdgeCount} edges"
    elif g.Root < 0 || g.Root >= n then
        Error $"Root {g.Root} out of bounds [0..{n - 1}]"
    elif g.Parent.Length < n || g.ScopeOwner.Length < n || g.RefTarget.Length < n then
        Error "SoA node arrays smaller than SyntaxNodeCount"
    elif g.Edges.Length < g.EdgeCount then
        Error "Edges array smaller than EdgeCount"
    else
        let nodes = a.Nodes
        let mutable err : string option = None
        let mutable rootCount = 0
        let mutable scopeBoundaries = 0

        // 1 & 4: Filing, Parent strict postorder, and exact ScopeOwner invariant
        let mutable i = 0
        while i < n && err.IsNone do
            let p = g.Parent.[i]
            let s = g.ScopeOwner.[i]
            let k = byte (nodes.[i].Header &&& 0xFF)
            if isScopeKindTable.[int k] <> 0uy then scopeBoundaries <- scopeBoundaries + 1
            if p = -1 then
                rootCount <- rootCount + 1
                if s <> i then
                    err <- Some $"Root node {i} has ScopeOwner {s} <> {i}"
            elif p <= i || p >= n then
                err <- Some $"Node {i} has invalid Parent {p} (must satisfy {i} < p < {n})"
            else
                let pk = byte (nodes.[p].Header &&& 0xFF)
                let expectedScope = if isScopeKindTable.[int pk] <> 0uy then p else g.ScopeOwner.[p]
                if s <> expectedScope then
                    err <- Some $"Node {i} has ScopeOwner {s}, expected {expectedScope} (parent={p}, pk={pk})"
            let r = g.RefTarget.[i]
            if r <> -1 && (r < 0 || r >= n) then
                err <- Some $"Node {i} has out-of-bounds RefTarget {r}"
            i <- i + 1

        // 2, 3 & 5: Edge closure, incidence, structural postorder, and reference consistency
        let mutable structCnt = 0
        let mutable refCnt = 0
        let mutable eIdx = 0
        while eIdx < g.EdgeCount && err.IsNone do
            let e = g.Edges.[eIdx]
            if e.Target < 0 || e.Target >= n then
                err <- Some $"Edge {eIdx} target {e.Target} out of bounds [0..{n - 1}]"
            elif e.SrcCount <= 0 then
                err <- Some $"Edge {eIdx} has non-positive SrcCount {e.SrcCount}"
            elif e.SrcCount = 1 then
                let src = e.SrcStart
                if src < 0 || src >= n then
                    err <- Some $"Edge {eIdx} source {src} out of bounds [0..{n - 1}]"
                else
                    match e.EdgeClass with
                    | PhgEdgeClass.Structural ->
                        structCnt <- structCnt + 1
                        if src >= e.Target then
                            err <- Some $"Structural edge {eIdx} violates postorder: src={src} >= target={e.Target}"
                        elif g.Parent.[src] <> e.Target then
                            err <- Some $"Structural edge {eIdx} disagrees with Parent[{src}]={g.Parent.[src]} (target={e.Target})"
                    | PhgEdgeClass.Reference ->
                        refCnt <- refCnt + 1
                        if g.RefTarget.[src] <> e.Target then
                            err <- Some $"Reference edge {eIdx} disagrees with RefTarget[{src}]={g.RefTarget.[src]} (target={e.Target})"
                    | _ -> ()
            else
                if e.SrcStart < 0 || e.SrcStart + e.SrcCount > g.EdgeSourceCount then
                    err <- Some $"Multi-source edge {eIdx} slice [{e.SrcStart}..{e.SrcStart + e.SrcCount}) out of EdgeSources bounds"
                else
                    let mutable j = 0
                    while j < e.SrcCount && err.IsNone do
                        let src = g.EdgeSources.[e.SrcStart + j]
                        if src < 0 || src >= n then
                            err <- Some $"Multi-source edge {eIdx} source[{j}]={src} out of bounds"
                        j <- j + 1
            eIdx <- eIdx + 1

        match err with
        | Some msg -> Error msg
        | None ->
            if structCnt <> g.StructuralEdgeCount then
                Error $"StructuralEdgeCount mismatch: counted={structCnt} recorded={g.StructuralEdgeCount}"
            elif refCnt <> g.ReferenceEdgeCount then
                Error $"ReferenceEdgeCount mismatch: counted={refCnt} recorded={g.ReferenceEdgeCount}"
            else
                Ok (PhgIntegrityReport(n, g.EdgeCount, structCnt, refCnt, rootCount, scopeBoundaries))
