module Fidelity.PHG.PhgRevision

open System
open System.Buffers.Binary
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgCsrGraph
open Fidelity.PHG.PhgPhysicalStores
open Fidelity.PHG.PhgBehavioralStores
open Fidelity.PHG.PhgBoundaryStore
open Fidelity.PHG.PhgReactiveStore

/// Synthetic Baker/saturation enrichment node kinds appended at `NodeId >= SyntaxNodeCount`.
module PhgEnrichmentKind =
    let [<Literal>] ClosureEnv        = 200uy
    let [<Literal>] EntryWrapper      = 201uy
    let [<Literal>] DemandWitness     = 202uy
    let [<Literal>] RegionScope       = 203uy
    let [<Literal>] RangeProof        = 204uy
    let [<Literal>] PartialAppWrapper = 205uy
    let [<Literal>] ContinuationFrame = 206uy
    let [<Literal>] LazyThunk         = 207uy
    let [<Literal>] MatchDispatch     = 208uy
    let [<Literal>] BoundsGuard       = 209uy

/// Escape classification per node (1 byte/node).
module PhgEscapeClass =
    let [<Literal>] LocalStack        = 0uy
    let [<Literal>] EscapesScope      = 1uy
    let [<Literal>] CapturedByClosure = 2uy
    let [<Literal>] Returned          = 3uy
    let [<Literal>] GlobalRoot        = 4uy

/// Demand/evaluation classification per node (1 byte/node).
module PhgDemandClass =
    let [<Literal>] Pure      = 0uy
    let [<Literal>] Eager     = 1uy
    let [<Literal>] Deferred  = 2uy
    let [<Literal>] Effectful = 3uy
    let [<Literal>] Boundary  = 4uy

/// Memory placement classification per node (1 byte/node).
module PhgPlacement =
    let [<Literal>] Register   = 0uy
    let [<Literal>] Stack      = 1uy
    let [<Literal>] StaticData = 2uy
    let [<Literal>] Arena      = 3uy
    let [<Literal>] Heap       = 4uy

/// Settled numeric width, signedness, real representation & rounding coeffect flags (`width-inference.md` §5, `numeric-selection.md` §9, `rounding.md` §3.2).
module PhgNumericFlags =
    let [<Literal>] Unsigned      = 0x01uy // bit 0: settled integer range has lo >= 0 (use extui/shrui/divui/ult)
    let [<Literal>] Settled       = 0x02uy // bit 1: scalar integer width coeffect is settled
    let [<Literal>] ElemSettled   = 0x04uy // bit 2: array element cell width coeffect is settled
    let [<Literal>] ElemUnsigned  = 0x08uy // bit 3: array element cell range has lo >= 0
    let [<Literal>] RealF32       = 0x10uy // bits 4..5 = 1: IEEE binary32 selected
    let [<Literal>] RealF64       = 0x20uy // bits 4..5 = 2: IEEE binary64 selected
    let [<Literal>] RealReprMask  = 0x30uy
    let [<Literal>] RoundToward0  = 0x40uy // bits 6..7 = 1: truncation toward zero
    let [<Literal>] RoundDirected = 0x80uy // bits 6..7 = 2: directed outward rounding required
    let [<Literal>] RoundMask     = 0xC0uy

/// Compact helper for 1-bit-per-node dense bitsets (0.125 bytes/node!).
module Bitset =
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline wordCount (n: int) : int = (n + 63) >>> 6

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline set (bits: uint64[]) (idx: int) =
        let w = idx >>> 6
        bits.[w] <- bits.[w] ||| (1UL <<< (idx &&& 63))

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline test (bits: uint64[]) (idx: int) : bool =
        ((bits.[idx >>> 6] >>> (idx &&& 63)) &&& 1UL) <> 0UL

    let popCount (bits: uint64[]) (nodeCount: int) : int =
        BitsetSimd.popCount bits nodeCount

/// Full typed, saturated, multi-file Struct-of-Arrays Program HyperGraph revision (`Fidelity.PHG`).
/// Zero dependency on Clef.Compiler.Service or legacy Fidelity.PSG; syntax nodes occupy `0 .. SyntaxNodeCount - 1`,
/// and Baker/saturation enrichment nodes append monotonically at `SyntaxNodeCount .. TotalNodeCount - 1`.
[<Struct>]
type PhgRevision =
    val RevisionId: int64
    val FileCount: int
    val FileNodeBases: int[]
    val FileNodeCounts: int[]
    val SyntaxNodeCount: int
    val TotalNodeCount: int
    val RootNodes: int[]
    val NodeKind: byte[]
    val NodeFile: uint16[]
    val SyntaxOrigin: int[]
    val Parent: int[]
    val ScopeOwner: int[]
    val RefTarget: int[]
    val NodeType: int[]
    val EscapeClass: byte[]
    val DemandClass: byte[]
    val Placement: byte[]
    val SsaVersion: int[]
    val RangeMin: int64[]
    val RangeMax: int64[]
    val RangeValid: uint64[]
    val SelectedWidth: byte[]
    val SelectedFlags: byte[]
    val ElemSelectedWidth: byte[]
    val RealRangeMin: float[]
    val RealRangeMax: float[]
    val RealRangeValid: uint64[]
    val Reachable: uint64[]
    val IntrinsicTag: uint16[]
    val StringPoolId: int[]
    val NumericMeet: PhgNumericMeet[]
    val Edges: PhgEdge[]
    val EdgeCount: int
    val StructuralEdgeCount: int
    val ReferenceEdgeCount: int
    val SemanticEdgeCount: int
    val Csr: PhgCsrIndex
    val Types: PhgTypeStore
    val Measures: PhgMeasureStore
    val Layouts: PhgLayoutStore
    val Strings: PhgStringPool
    val SrtpWitnesses: PhgSrtpWitness[]
    val SrtpWitnessCount: int
    val Callables: PhgCallableStore
    val Continuations: PhgContinuationStore
    val Decisions: PhgDecisionStore
    val Regions: PhgRegionStore
    val Obligations: PhgObligationStore
    val Boundaries: PhgBoundaryStore
    val Grades: PhgGradeStore
    val AccessRegions: PhgAccessRegionStore
    val Reactive: PhgReactiveStore
    val Substrates: PhgSubstrateStore
    val SourceFingerprint: uint64
    new(revisionId, fileCount, fileNodeBases, fileNodeCounts, syntaxNodeCount, totalNodeCount, rootNodes,
        nodeKind, nodeFile, syntaxOrigin, parent, scopeOwner, refTarget, nodeType,
        escapeClass, demandClass, placement, ssaVersion, rangeMin, rangeMax, rangeValid,
        selectedWidth, selectedFlags, elemSelectedWidth, realRangeMin, realRangeMax, realRangeValid,
        reachable, intrinsicTag, stringPoolId, numericMeet,
        edges, edgeCount, structuralEdgeCount, referenceEdgeCount, semanticEdgeCount,
        csr, types, measures, layouts, strings, srtpWitnesses, srtpWitnessCount,
        callables, continuations, decisions, regions, obligations, boundaries, grades, accessRegions, reactive, substrates, sourceFingerprint) =
        { RevisionId = revisionId
          FileCount = fileCount
          FileNodeBases = fileNodeBases
          FileNodeCounts = fileNodeCounts
          SyntaxNodeCount = syntaxNodeCount
          TotalNodeCount = totalNodeCount
          RootNodes = rootNodes
          NodeKind = nodeKind
          NodeFile = nodeFile
          SyntaxOrigin = syntaxOrigin
          Parent = parent
          ScopeOwner = scopeOwner
          RefTarget = refTarget
          NodeType = nodeType
          EscapeClass = escapeClass
          DemandClass = demandClass
          Placement = placement
          SsaVersion = ssaVersion
          RangeMin = rangeMin
          RangeMax = rangeMax
          RangeValid = rangeValid
          SelectedWidth = selectedWidth
          SelectedFlags = selectedFlags
          ElemSelectedWidth = elemSelectedWidth
          RealRangeMin = realRangeMin
          RealRangeMax = realRangeMax
          RealRangeValid = realRangeValid
          Reachable = reachable
          IntrinsicTag = intrinsicTag
          StringPoolId = stringPoolId
          NumericMeet = numericMeet
          Edges = edges
          EdgeCount = edgeCount
          StructuralEdgeCount = structuralEdgeCount
          ReferenceEdgeCount = referenceEdgeCount
          SemanticEdgeCount = semanticEdgeCount
          Csr = csr
          Types = types
          Measures = measures
          Layouts = layouts
          Strings = strings
          SrtpWitnesses = srtpWitnesses
          SrtpWitnessCount = srtpWitnessCount
          Callables = callables
          Continuations = continuations
          Decisions = decisions
          Regions = regions
          Obligations = obligations
          Boundaries = boundaries
          Grades = grades
          AccessRegions = accessRegions
          Reactive = reactive
          Substrates = substrates
          SourceFingerprint = sourceFingerprint }

    member this.Fractional : PhgFractionalStore = this.Substrates.Fractional
    member this.Contracts : PhgContractStore = this.Substrates.Contracts

    /// Total live SoA bytes occupied by this saturated PhgRevision (excl. source arenas).
    member this.LiveBytes : int =
        let n = this.TotalNodeCount
        let bits = Bitset.wordCount n * 8 * 2
        let typeBytes = this.Types.Count * 13 + this.Types.ArgCount * 4
        let physBytes =
            this.Strings.ByteLength + this.Layouts.TypeCount * 17 +
            this.Layouts.ClosureCount * 28 + this.Layouts.CaptureSlotCount * 16 +
            this.SrtpWitnessCount * 16
        let behavBytes =
            this.Callables.Count * 24 +
            this.Continuations.FrameCount * 32 + this.Continuations.SlotCount * 20 + this.Continuations.FrontierCount * 16 +
            this.Decisions.PlanCount * 24 + this.Decisions.NodeCount * 24 +
            this.Regions.RegionCount * 24 + this.Regions.OpCount * 24 +
            this.Obligations.Count * 32 +
            this.Boundaries.ExternCount * 64 + this.Boundaries.ParamCount * 32 +
            this.Boundaries.CallbackCount * 16 + this.Boundaries.StructCount * 32 + this.Boundaries.FieldCount * 28
        n * (1 + 2 + 4 + 4 + 4 + 4 + 4 + 1 + 1 + 1 + 4 + 8 + 8 + 2 + 4 + 4) + bits + this.EdgeCount * 16 + typeBytes + physBytes + behavBytes

/// Reusable pooled SoA column buffers for near-zero-allocation repeated compiler checks!
[<Sealed>]
type PhgRevisionWorkspace(?initialNodes: int) =
    let initCap = max 256 (defaultArg initialNodes 1024)
    let mutable nodeKind = GC.AllocateUninitializedArray<byte> initCap
    let mutable nodeFile = GC.AllocateUninitializedArray<uint16> initCap
    let mutable syntaxOrigin = GC.AllocateUninitializedArray<int> initCap
    let mutable parent = GC.AllocateUninitializedArray<int> initCap
    let mutable scopeOwner = GC.AllocateUninitializedArray<int> initCap
    let mutable refTarget = GC.AllocateUninitializedArray<int> initCap
    let mutable nodeType = GC.AllocateUninitializedArray<int> initCap
    let mutable escapeClass = GC.AllocateUninitializedArray<byte> initCap
    let mutable demandClass = GC.AllocateUninitializedArray<byte> initCap
    let mutable placement = GC.AllocateUninitializedArray<byte> initCap
    let mutable ssaVersion = GC.AllocateUninitializedArray<int> initCap
    let mutable rangeMin = GC.AllocateUninitializedArray<int64> initCap
    let mutable rangeMax = GC.AllocateUninitializedArray<int64> initCap
    let mutable rangeValid = Array.zeroCreate<uint64> (Bitset.wordCount initCap)
    let mutable selectedWidth = GC.AllocateUninitializedArray<byte> initCap
    let mutable selectedFlags = GC.AllocateUninitializedArray<byte> initCap
    let mutable elemSelectedWidth = GC.AllocateUninitializedArray<byte> initCap
    let mutable realRangeMin = GC.AllocateUninitializedArray<float> initCap
    let mutable realRangeMax = GC.AllocateUninitializedArray<float> initCap
    let mutable realRangeValid = Array.zeroCreate<uint64> (Bitset.wordCount initCap)
    let mutable reachable = Array.zeroCreate<uint64> (Bitset.wordCount initCap)
    let mutable intrinsicTag = GC.AllocateUninitializedArray<uint16> initCap
    let mutable stringPoolId = GC.AllocateUninitializedArray<int> initCap
    let mutable numericMeet = GC.AllocateUninitializedArray<PhgNumericMeet> initCap
    let mutable edges = GC.AllocateUninitializedArray<PhgEdge> (initCap + (initCap >>> 2))
    let mutable srtpWitnesses = GC.AllocateUninitializedArray<PhgSrtpWitness> 128
    let mutable srtpWitnessCount = 0

    let csrWs = PhgCsrWorkspace(initCap)
    let types = PhgTypeStore(max 256 (initCap >>> 2))
    let measures = PhgMeasureStore(64)
    let layouts = PhgLayoutStore(max 256 (initCap >>> 2))
    let strings = PhgStringPool(1024, 128)
    let callables = PhgCallableStore(128)
    let continuations = PhgContinuationStore(64)
    let decisions = PhgDecisionStore(64)
    let regions = PhgRegionStore(64)
    let obligations = PhgObligationStore(128)
    let boundaries = PhgBoundaryStore(32)
    let grades = PhgGradeStore()
    let accessRegions = PhgAccessRegionStore()
    let substrates = PhgSubstrateStore()

    member _.EnsureNodeCapacity(needed: int, preserveCount: int) =
        if nodeKind.Length < needed then
            let mutable cap = max 256 (nodeKind.Length * 2)
            while cap < needed do cap <- cap * 2
            let grow (arr: 'T[]) =
                let next = GC.AllocateUninitializedArray<'T> cap
                if preserveCount > 0 then Array.Copy(arr, 0, next, 0, min preserveCount arr.Length)
                next
            nodeKind <- grow nodeKind
            nodeFile <- grow nodeFile
            syntaxOrigin <- grow syntaxOrigin
            parent <- grow parent
            scopeOwner <- grow scopeOwner
            refTarget <- grow refTarget
            nodeType <- grow nodeType
            escapeClass <- grow escapeClass
            demandClass <- grow demandClass
            placement <- grow placement
            ssaVersion <- grow ssaVersion
            rangeMin <- grow rangeMin
            rangeMax <- grow rangeMax
            selectedWidth <- grow selectedWidth
            selectedFlags <- grow selectedFlags
            elemSelectedWidth <- grow elemSelectedWidth
            realRangeMin <- grow realRangeMin
            realRangeMax <- grow realRangeMax
            intrinsicTag <- grow intrinsicTag
            stringPoolId <- grow stringPoolId
            numericMeet <- grow numericMeet
            let wc = Bitset.wordCount cap
            let nrv = Array.zeroCreate<uint64> wc
            let nrrv = Array.zeroCreate<uint64> wc
            let nrc = Array.zeroCreate<uint64> wc
            if preserveCount > 0 then
                let pwc = min (Bitset.wordCount preserveCount) rangeValid.Length
                Array.Copy(rangeValid, 0, nrv, 0, pwc)
                Array.Copy(realRangeValid, 0, nrrv, 0, pwc)
                Array.Copy(reachable, 0, nrc, 0, pwc)
            rangeValid <- nrv
            realRangeValid <- nrrv
            reachable <- nrc

    member _.EnsureEdgeCapacity(needed: int, preserveCount: int) =
        if edges.Length < needed then
            let mutable cap = max 256 (edges.Length * 2)
            while cap < needed do cap <- cap * 2
            let next = GC.AllocateUninitializedArray<PhgEdge> cap
            if preserveCount > 0 then Array.Copy(edges, 0, next, 0, min preserveCount edges.Length)
            edges <- next

    member _.ResetSrtp() = srtpWitnessCount <- 0

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.AddSrtpWitness(w: PhgSrtpWitness) =
        if srtpWitnessCount >= srtpWitnesses.Length then
            let next = GC.AllocateUninitializedArray<PhgSrtpWitness>(srtpWitnesses.Length * 2)
            Array.Copy(srtpWitnesses, 0, next, 0, srtpWitnessCount)
            srtpWitnesses <- next
        srtpWitnesses.[srtpWitnessCount] <- w
        srtpWitnessCount <- srtpWitnessCount + 1

    member _.NodeKind = nodeKind
    member _.NodeFile = nodeFile
    member _.SyntaxOrigin = syntaxOrigin
    member _.Parent = parent
    member _.ScopeOwner = scopeOwner
    member _.RefTarget = refTarget
    member _.NodeType = nodeType
    member _.EscapeClass = escapeClass
    member _.DemandClass = demandClass
    member _.Placement = placement
    member _.SsaVersion = ssaVersion
    member _.RangeMin = rangeMin
    member _.RangeMax = rangeMax
    member _.RangeValid = rangeValid
    member _.SelectedWidth = selectedWidth
    member _.SelectedFlags = selectedFlags
    member _.ElemSelectedWidth = elemSelectedWidth
    member _.RealRangeMin = realRangeMin
    member _.RealRangeMax = realRangeMax
    member _.RealRangeValid = realRangeValid
    member _.Reachable = reachable
    member _.IntrinsicTag = intrinsicTag
    member _.StringPoolId = stringPoolId
    member _.NumericMeet = numericMeet
    member _.Edges = edges
    member _.SrtpWitnesses = srtpWitnesses
    member _.SrtpWitnessCount = srtpWitnessCount
    member _.CsrWs = csrWs
    member _.Types = types
    member _.Measures = measures
    member _.Layouts = layouts
    member _.Strings = strings
    member _.Callables = callables
    member _.Continuations = continuations
    member _.Decisions = decisions
    member _.Regions = regions
    member _.Obligations = obligations
    member _.Boundaries = boundaries
    member _.Grades = grades
    member _.AccessRegions = accessRegions
    member _.Substrates = substrates
    member _.Fractional = substrates.Fractional
    member _.Contracts = substrates.Contracts

/// O(N + E) integrity verification for a saturated PhgRevision (incl. CSR, StringPool, Layouts, Measures).
module PhgRevisionIntegrity =
    [<Struct>]
    type RevisionIntegrityReport =
        val SyntaxNodes: int
        val EnrichmentNodes: int
        val TotalEdges: int
        val ReachableNodes: int
        val TypedNodes: int
        val RangeResolvedNodes: int
        new(syntaxNodes, enrichmentNodes, totalEdges, reachableNodes, typedNodes, rangeResolvedNodes) =
            { SyntaxNodes = syntaxNodes
              EnrichmentNodes = enrichmentNodes
              TotalEdges = totalEdges
              ReachableNodes = reachableNodes
              TypedNodes = typedNodes
              RangeResolvedNodes = rangeResolvedNodes }

    let check (rev: PhgRevision) : Result<RevisionIntegrityReport, string> =
        let n = rev.TotalNodeCount
        let sn = rev.SyntaxNodeCount
        if sn < 0 || n < sn then
            Error $"Invalid node counts: syntax={sn}, total={n}"
        elif n = 0 then
            Ok (RevisionIntegrityReport(0, 0, rev.EdgeCount, 0, 0, 0))
        else
            let mutable err : string option = None
            let mutable typed = 0
            let mutable i = 0
            let strCount = rev.Strings.EntryCount
            while i < n && err.IsNone do
                let p = rev.Parent.[i]
                if p <> -1 && (p < 0 || p >= n) then
                    err <- Some $"Node {i} parent {p} out of bounds [0..{n - 1}]"
                elif i < sn && p <> -1 && p < sn && p <= i then
                    err <- Some $"Syntax node {i} violates postorder parent {p}"
                let s = rev.ScopeOwner.[i]
                if s < 0 || s >= n then
                    err <- Some $"Node {i} scopeOwner {s} out of bounds"
                let r = rev.RefTarget.[i]
                if r <> -1 && (r < 0 || r >= n) then
                    err <- Some $"Node {i} refTarget {r} out of bounds"
                let t = rev.NodeType.[i]
                if t < 0 || t >= rev.Types.Count then
                    err <- Some $"Node {i} type {t} out of bounds [0..{rev.Types.Count - 1}]"
                else
                    let tk = rev.Types.KindOf(t)
                    if tk <> PhgTypeKind.Unknown && tk <> PhgTypeKind.Error then
                        typed <- typed + 1
                let spId = rev.StringPoolId.[i]
                if spId <> -1 && (spId < 0 || spId >= strCount) then
                    err <- Some $"Node {i} StringPoolId {spId} out of bounds [0..{strCount - 1}]"
                if Bitset.test rev.RangeValid i && rev.RangeMin.[i] > rev.RangeMax.[i] then
                    err <- Some $"Node {i} inverted range [{rev.RangeMin.[i]}..{rev.RangeMax.[i]}]"
                i <- i + 1

            let mutable ei = 0
            while ei < rev.EdgeCount && err.IsNone do
                let e = rev.Edges.[ei]
                if e.Target < 0 || e.Target >= n then
                    err <- Some $"Edge {ei} target {e.Target} out of bounds"
                elif e.SrcCount = 1 && (e.SrcStart < 0 || e.SrcStart >= n) then
                    err <- Some $"Edge {ei} source {e.SrcStart} out of bounds"
                elif e.EdgeClass = PhgEdgeClass.Structural && e.SrcStart < sn && e.Target < sn && e.SrcStart >= e.Target then
                    err <- Some $"Structural edge {ei} violates syntax postorder: {e.SrcStart} >= {e.Target}"
                ei <- ei + 1

            // Verify CSR monotonic offsets if built
            if err.IsNone && rev.Csr.NodeCount > 0 then
                if rev.Csr.NodeCount <> n then
                    err <- Some $"CSR NodeCount {rev.Csr.NodeCount} <> TotalNodeCount {n}"
                elif rev.Csr.RowOffsets.[0] <> 0 || rev.Csr.RowOffsets.[n] <> rev.Csr.EdgeCount then
                    err <- Some $"CSR boundary offset mismatch"

            // Verify ClosureEnvLayout offsets are strictly monotonic and within TotalBytes
            let mutable ci = 0
            while ci < rev.Layouts.ClosureCount && err.IsNone do
                let cl = rev.Layouts.ClosureLayouts.[ci]
                if cl.EnrichmentNodeId < sn || cl.EnrichmentNodeId >= n then
                    err <- Some $"ClosureEnvLayout {ci} EnrichmentNodeId {cl.EnrichmentNodeId} out of enrichment range [{sn}..{n - 1}]"
                elif cl.TotalBytes < cl.PrefixBytes then
                    err <- Some $"ClosureEnvLayout {ci} TotalBytes {cl.TotalBytes} < PrefixBytes {cl.PrefixBytes}"
                else
                    let mutable prevEnd = cl.PrefixBytes
                    let mutable si = 0
                    while si < cl.SlotCount && err.IsNone do
                        let sl = rev.Layouts.CaptureSlots.[cl.SlotStart + si]
                        if sl.ByteOffset < prevEnd || sl.ByteOffset + sl.ByteSize > cl.TotalBytes then
                            err <- Some $"ClosureEnvLayout {ci} slot {si} offset [{sl.ByteOffset}..{sl.ByteOffset + sl.ByteSize}) invalid"
                        prevEnd <- sl.ByteOffset + sl.ByteSize
                        si <- si + 1
                ci <- ci + 1

            // Verify ContinuationFrames alignment & non-overlap per `continuation_frame_layout_wf`
            let mutable fi = 0
            while fi < rev.Continuations.FrameCount && err.IsNone do
                let fr = rev.Continuations.Frames.[fi]
                if fr.EnrichmentNodeId < sn || fr.EnrichmentNodeId >= n then
                    err <- Some $"ContinuationFrame {fi} EnrichmentNodeId {fr.EnrichmentNodeId} out of bounds"
                elif fr.TotalBytes < 4 || fr.SlotCount < 1 then
                    err <- Some $"ContinuationFrame {fi} invalid header size {fr.TotalBytes}"
                else
                    let mutable prevEnd = 0
                    let mutable si = 0
                    while si < fr.SlotCount && err.IsNone do
                        let sl = rev.Continuations.Slots.[fr.SlotStart + si]
                        if sl.ByteOffset < prevEnd || sl.ByteOffset + sl.ByteSize > fr.TotalBytes ||
                           (sl.AlignBytes > 1 && sl.ByteOffset % sl.AlignBytes <> 0) then
                            err <- Some $"ContinuationFrame {fi} slot {si} invalid alignment/offset [{sl.ByteOffset}..{sl.ByteOffset + sl.ByteSize})"
                        prevEnd <- sl.ByteOffset + sl.ByteSize
                        si <- si + 1
                fi <- fi + 1

            // Verify MatchPlans & DecisionNodes indices
            let mutable mi = 0
            let dNodeCount = rev.Decisions.NodeCount
            while mi < rev.Decisions.PlanCount && err.IsNone do
                let mp = rev.Decisions.Plans.[mi]
                if mp.MatchNodeId < 0 || mp.MatchNodeId >= n then
                    err <- Some $"MatchPlan {mi} MatchNodeId {mp.MatchNodeId} out of bounds"
                elif mp.DecisionCount > 0 && (mp.RootDecisionIdx < 0 || mp.RootDecisionIdx >= dNodeCount) then
                    err <- Some $"MatchPlan {mi} RootDecisionIdx {mp.RootDecisionIdx} out of bounds"
                mi <- mi + 1

            // Verify RegionDescriptors & Obligations site bounds
            let mutable ri = 0
            while ri < rev.Regions.RegionCount && err.IsNone do
                let rg = rev.Regions.Regions.[ri]
                if rg.ScopeNodeId < 0 || rg.ScopeNodeId >= n then
                    err <- Some $"Region {ri} ScopeNodeId {rg.ScopeNodeId} out of bounds"
                ri <- ri + 1

            let mutable oi = 0
            while oi < rev.Obligations.Count && err.IsNone do
                let ob = rev.Obligations.Items.[oi]
                if ob.SiteNodeId < 0 || ob.SiteNodeId >= n then
                    err <- Some $"Obligation {oi} SiteNodeId {ob.SiteNodeId} out of bounds"
                oi <- oi + 1

            if err.IsNone && rev.Boundaries.ExternCount > 0 then
                match rev.Boundaries.Validate() with
                | Ok () -> ()
                | Error bErr -> err <- Some bErr

            match err with
            | Some msg -> Error msg
            | None ->
                let reachCnt = Bitset.popCount rev.Reachable n
                let rangeCnt = Bitset.popCount rev.RangeValid n
                Ok (RevisionIntegrityReport(sn, n - sn, rev.EdgeCount, reachCnt, typed, rangeCnt))

/// FPHGIDX4 zero-copy binary image codec for full typed, saturated, physically-laid-out & behaviorally-lowered `PhgRevision`!
/// 96-byte header + 8-byte aligned contiguous SoA sections readable via `MemoryMarshal.Cast` with 0 B allocated on open!
module PhgRevisionBinary =
    let [<Literal>] HeaderBytes = 96
    let [<Literal>] MagicU64 = 0x3458444947485046UL // ASCII "FPHGIDX4"
    /// SchemaVersion 2: appends aligned 24-byte `PhgContractEntry` table after `Obligations`
    /// and reserves T3/T4 feature flag bits in header bytes 94..95.
    let [<Literal>] CurrentSchemaVersion = 2us

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline private align8 (n: int) : int = (n + 7) &&& ~~~7

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline private writeSpan (dest: Span<byte>) (off: byref<int>) (bytes: ReadOnlySpan<byte>) =
        let len = bytes.Length
        let pad = align8 len
        if len > 0 then bytes.CopyTo(dest.Slice(off, len))
        if pad > len then dest.Slice(off + len, pad - len).Clear()
        off <- off + pad

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline private takeSpan (data: ReadOnlySpan<byte>) (off: byref<int>) (len: int) : ReadOnlySpan<byte> =
        let s = data.Slice(off, len)
        off <- off + align8 len
        s

    let requiredBytes (rev: PhgRevision) : int =
        let n = rev.TotalNodeCount
        let wc = Bitset.wordCount n
        let tc = rev.Types.Count
        let lt = rev.Layouts.TypeCount
        let sb = rev.Strings.ByteLength
        let cc = rev.Layouts.ClosureCount
        let sc = rev.SrtpWitnessCount
        let cab = rev.Callables.Count
        let cfr = rev.Continuations.FrameCount
        let csl = rev.Continuations.SlotCount
        let efr = rev.Continuations.FrontierCount
        let mpl = rev.Decisions.PlanCount
        let dnd = rev.Decisions.NodeCount
        let rgc = rev.Regions.RegionCount
        let cop = rev.Regions.OpCount
        let obc = rev.Obligations.Count
        let ctc = rev.Contracts.EntryCount
        HeaderBytes
        + align8 n                     // NodeKind
        + align8 (n * 4)               // Parent
        + align8 (n * 4)               // ScopeOwner
        + align8 (n * 4)               // RefTarget
        + align8 (n * 4)               // NodeType
        + align8 n                     // EscapeClass
        + align8 n                     // DemandClass
        + align8 n                     // Placement
        + align8 (n * 4)               // SsaVersion
        + align8 (wc * 8)              // Reachable
        + align8 (wc * 8)              // RangeValid
        + align8 (n * 2)               // IntrinsicTag
        + align8 (n * 4)               // StringPoolId
        + align8 (n * 4)               // NumericMeet
        + rev.EdgeCount * 16           // Edges
        + align8 tc                    // TypeKinds
        + align8 (tc * 4)              // TypeData0
        + align8 (tc * 4)              // TypeData1
        + align8 (lt * 4)              // LayoutSizes
        + align8 (lt * 4)              // LayoutAligns
        + align8 sb                    // StringPoolBytes
        + align8 (cc * 28)             // ClosureLayouts
        + align8 (sc * 16)             // SrtpWitnesses
        + align8 (cab * 24)            // Callables
        + align8 (cfr * 32)            // ContinuationFrames
        + align8 (csl * 20)            // ContinuationSlots
        + align8 (efr * 16)            // EagerFrontiers
        + align8 (mpl * 24)            // MatchPlans
        + align8 (dnd * 24)            // DecisionNodes
        + align8 (rgc * 24)            // Regions
        + align8 (cop * 24)            // CollectionOps
        + align8 (obc * 32)            // Obligations
        + align8 (ctc * 24)            // Contracts (PhgContractEntry, T1/T2 + reserved T3/T4 slots)

    let encodeInto (rev: PhgRevision) (dest: Span<byte>) : int =
        let total = requiredBytes rev
        if dest.Length < total then invalidArg (nameof dest) $"Need {total} bytes, got {dest.Length}"
        let n = rev.TotalNodeCount
        let wc = Bitset.wordCount n
        let tc = rev.Types.Count
        let lt = rev.Layouts.TypeCount
        let sb = rev.Strings.ByteLength
        let cc = rev.Layouts.ClosureCount
        let sc = rev.SrtpWitnessCount
        let cab = rev.Callables.Count
        let cfr = rev.Continuations.FrameCount
        let csl = rev.Continuations.SlotCount
        let efr = rev.Continuations.FrontierCount
        let mpl = rev.Decisions.PlanCount
        let dnd = rev.Decisions.NodeCount
        let rgc = rev.Regions.RegionCount
        let cop = rev.Regions.OpCount
        let obc = rev.Obligations.Count
        let ctc = rev.Contracts.EntryCount
        let mutable off = HeaderBytes

        writeSpan dest &off (ReadOnlySpan<byte>(rev.NodeKind, 0, n))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.Parent, 0, n)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.ScopeOwner, 0, n)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.RefTarget, 0, n)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.NodeType, 0, n)))
        writeSpan dest &off (ReadOnlySpan<byte>(rev.EscapeClass, 0, n))
        writeSpan dest &off (ReadOnlySpan<byte>(rev.DemandClass, 0, n))
        writeSpan dest &off (ReadOnlySpan<byte>(rev.Placement, 0, n))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.SsaVersion, 0, n)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<uint64>(rev.Reachable, 0, wc)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<uint64>(rev.RangeValid, 0, wc)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<uint16>(rev.IntrinsicTag, 0, n)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.StringPoolId, 0, n)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgNumericMeet>(rev.NumericMeet, 0, n)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgEdge>(rev.Edges, 0, rev.EdgeCount)))
        writeSpan dest &off (ReadOnlySpan<byte>(rev.Types.Kinds, 0, tc))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.Types.Data0, 0, tc)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.Types.Data1, 0, tc)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.Layouts.SizeBytes, 0, lt)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<int>(rev.Layouts.AlignBytes, 0, lt)))
        writeSpan dest &off (ReadOnlySpan<byte>(rev.Strings.Bytes, 0, sb))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgClosureEnvLayout>(rev.Layouts.ClosureLayouts, 0, cc)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgSrtpWitness>(rev.SrtpWitnesses, 0, sc)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgCallableEntry>(rev.Callables.Entries, 0, cab)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgContinuationFrame>(rev.Continuations.Frames, 0, cfr)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgContinuationSlot>(rev.Continuations.Slots, 0, csl)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgEagerFrontier>(rev.Continuations.Frontiers, 0, efr)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgMatchPlan>(rev.Decisions.Plans, 0, mpl)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgDecisionNode>(rev.Decisions.Nodes, 0, dnd)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgRegionDescriptor>(rev.Regions.Regions, 0, rgc)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgCollectionOp>(rev.Regions.Ops, 0, cop)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgObligation>(rev.Obligations.Items, 0, obc)))
        writeSpan dest &off (MemoryMarshal.AsBytes(ReadOnlySpan<PhgContractEntry>(rev.Contracts.Entries, 0, ctc)))

        let checksum = hashBytes64 (Span<byte>.op_Implicit(dest.Slice(HeaderBytes, total - HeaderBytes)))
        let featureFlags = if ctc > 0 then PhgContractFeatureFlags.HasContracts else PhgContractFeatureFlags.None
        BinaryPrimitives.WriteUInt64LittleEndian(dest.Slice(0, 8), MagicU64)
        BinaryPrimitives.WriteInt64LittleEndian(dest.Slice(8, 8), rev.RevisionId)
        BinaryPrimitives.WriteUInt64LittleEndian(dest.Slice(16, 8), rev.SourceFingerprint)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(24, 4), rev.SyntaxNodeCount)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(28, 4), n)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(32, 4), rev.EdgeCount)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(36, 4), tc)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(40, 4), lt)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(44, 4), sb)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(48, 4), (cc &&& 0xFFFF) ||| (sc <<< 16))
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(52, 4), total)
        BinaryPrimitives.WriteUInt64LittleEndian(dest.Slice(56, 8), checksum)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(64, 4), cab)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(68, 4), (cfr &&& 0xFFFF) ||| (csl <<< 16))
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(72, 4), (efr &&& 0xFFFF) ||| (mpl <<< 16))
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(76, 4), dnd)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(80, 4), (rgc &&& 0xFFFF) ||| (cop <<< 16))
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(84, 4), obc)
        BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(88, 4), ctc)
        BinaryPrimitives.WriteUInt16LittleEndian(dest.Slice(92, 2), CurrentSchemaVersion)
        BinaryPrimitives.WriteUInt16LittleEndian(dest.Slice(94, 2), featureFlags)
        total

    let encode (rev: PhgRevision) : byte[] =
        let buf = GC.AllocateUninitializedArray<byte>(requiredBytes rev)
        encodeInto rev (Span<byte>(buf)) |> ignore
        buf

    /// Zero-copy ref-struct view over an FPHGIDX4 binary revision (0 bytes allocated on open!).
    [<IsByRefLike; Struct>]
    type PhgRevisionView =
        val RevisionId: int64
        val SourceFingerprint: uint64
        val SyntaxNodeCount: int
        val TotalNodeCount: int
        val NodeKind: ReadOnlySpan<byte>
        val Parent: ReadOnlySpan<int>
        val ScopeOwner: ReadOnlySpan<int>
        val RefTarget: ReadOnlySpan<int>
        val NodeType: ReadOnlySpan<int>
        val EscapeClass: ReadOnlySpan<byte>
        val DemandClass: ReadOnlySpan<byte>
        val Placement: ReadOnlySpan<byte>
        val SsaVersion: ReadOnlySpan<int>
        val Reachable: ReadOnlySpan<uint64>
        val RangeValid: ReadOnlySpan<uint64>
        val IntrinsicTag: ReadOnlySpan<uint16>
        val StringPoolId: ReadOnlySpan<int>
        val NumericMeet: ReadOnlySpan<PhgNumericMeet>
        val Edges: ReadOnlySpan<PhgEdge>
        val TypeKinds: ReadOnlySpan<byte>
        val LayoutSizes: ReadOnlySpan<int>
        val LayoutAligns: ReadOnlySpan<int>
        val StringPoolBytes: ReadOnlySpan<byte>
        val ClosureLayouts: ReadOnlySpan<PhgClosureEnvLayout>
        val SrtpWitnesses: ReadOnlySpan<PhgSrtpWitness>
        val Callables: ReadOnlySpan<PhgCallableEntry>
        val ContinuationFrames: ReadOnlySpan<PhgContinuationFrame>
        val ContinuationSlots: ReadOnlySpan<PhgContinuationSlot>
        val EagerFrontiers: ReadOnlySpan<PhgEagerFrontier>
        val MatchPlans: ReadOnlySpan<PhgMatchPlan>
        val DecisionNodes: ReadOnlySpan<PhgDecisionNode>
        val Regions: ReadOnlySpan<PhgRegionDescriptor>
        val CollectionOps: ReadOnlySpan<PhgCollectionOp>
        val Obligations: ReadOnlySpan<PhgObligation>
        val Contracts: ReadOnlySpan<PhgContractEntry>
        val SchemaVersion: uint16
        val FeatureFlags: uint16
        new(revisionId, fp, sn, n, nk, parent, scope, refT, nodeTy, esc, dem, plc, ssa, reach, rv,
            intr, spid, nm, edges, tk, ls, la, spb, cl, sw,
            cab, cfr, csl, efr, mpl, dnd, rg, cop, obs, contracts, schemaVer, featureFlags) =
            { RevisionId = revisionId; SourceFingerprint = fp; SyntaxNodeCount = sn; TotalNodeCount = n
              NodeKind = nk; Parent = parent; ScopeOwner = scope; RefTarget = refT; NodeType = nodeTy
              EscapeClass = esc; DemandClass = dem; Placement = plc; SsaVersion = ssa
              Reachable = reach; RangeValid = rv; IntrinsicTag = intr; StringPoolId = spid; NumericMeet = nm
              Edges = edges; TypeKinds = tk; LayoutSizes = ls; LayoutAligns = la; StringPoolBytes = spb
              ClosureLayouts = cl; SrtpWitnesses = sw
              Callables = cab; ContinuationFrames = cfr; ContinuationSlots = csl; EagerFrontiers = efr
              MatchPlans = mpl; DecisionNodes = dnd; Regions = rg; CollectionOps = cop; Obligations = obs
              Contracts = contracts; SchemaVersion = schemaVer; FeatureFlags = featureFlags }

    let openZeroCopy (data: ReadOnlySpan<byte>) (verifyChecksum: bool) (view: outref<PhgRevisionView>) : Result<unit, string> =
        if data.Length < HeaderBytes then Error "FPHGIDX4 truncated header"
        else
            let magic = BinaryPrimitives.ReadUInt64LittleEndian(data.Slice(0, 8))
            let revId = BinaryPrimitives.ReadInt64LittleEndian(data.Slice(8, 8))
            let fp = BinaryPrimitives.ReadUInt64LittleEndian(data.Slice(16, 8))
            let sn = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(24, 4))
            let n = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(28, 4))
            let ec = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(32, 4))
            let tc = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(36, 4))
            let lt = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(40, 4))
            let sb = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(44, 4))
            let pack = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(48, 4))
            let cc = pack &&& 0xFFFF
            let sc = int (uint32 pack >>> 16)
            let total = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(52, 4))
            let checksum = BinaryPrimitives.ReadUInt64LittleEndian(data.Slice(56, 8))
            let cab = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(64, 4))
            let packCont = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(68, 4))
            let cfr = packCont &&& 0xFFFF
            let csl = int (uint32 packCont >>> 16)
            let packFm = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(72, 4))
            let efr = packFm &&& 0xFFFF
            let mpl = int (uint32 packFm >>> 16)
            let dnd = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(76, 4))
            let packRg = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(80, 4))
            let rgc = packRg &&& 0xFFFF
            let cop = int (uint32 packRg >>> 16)
            let obc = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(84, 4))
            let ctc = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(88, 4))
            let schemaVer = BinaryPrimitives.ReadUInt16LittleEndian(data.Slice(92, 2))
            let featureFlags = BinaryPrimitives.ReadUInt16LittleEndian(data.Slice(94, 2))
            if magic <> MagicU64 then Error "Invalid FPHGIDX4 magic"
            elif schemaVer > CurrentSchemaVersion then Error $"Unsupported FPHGIDX4 schema version {schemaVer}"
            elif total < HeaderBytes || total > data.Length || n < 0 || ec < 0 || tc < 0 || lt < 0 || sb < 0 || cab < 0 || dnd < 0 || obc < 0 || ctc < 0 then
                Error "Invalid FPHGIDX4 lengths"
            elif verifyChecksum && hashBytes64 (data.Slice(HeaderBytes, total - HeaderBytes)) <> checksum then
                Error "FPHGIDX4 payload checksum mismatch"
            else
                let wc = Bitset.wordCount n
                let mutable off = HeaderBytes
                let nk = takeSpan data &off n
                let par = MemoryMarshal.Cast<byte, int>(takeSpan data &off (n * 4))
                let scArr = MemoryMarshal.Cast<byte, int>(takeSpan data &off (n * 4))
                let rf = MemoryMarshal.Cast<byte, int>(takeSpan data &off (n * 4))
                let nt = MemoryMarshal.Cast<byte, int>(takeSpan data &off (n * 4))
                let esc = takeSpan data &off n
                let dem = takeSpan data &off n
                let plc = takeSpan data &off n
                let ssa = MemoryMarshal.Cast<byte, int>(takeSpan data &off (n * 4))
                let rch = MemoryMarshal.Cast<byte, uint64>(takeSpan data &off (wc * 8))
                let rv = MemoryMarshal.Cast<byte, uint64>(takeSpan data &off (wc * 8))
                let intr = MemoryMarshal.Cast<byte, uint16>(takeSpan data &off (n * 2))
                let spid = MemoryMarshal.Cast<byte, int>(takeSpan data &off (n * 4))
                let nm = MemoryMarshal.Cast<byte, PhgNumericMeet>(takeSpan data &off (n * 4))
                let edg = MemoryMarshal.Cast<byte, PhgEdge>(takeSpan data &off (ec * 16))
                let tk = takeSpan data &off tc
                let _td0 = takeSpan data &off (tc * 4)
                let _td1 = takeSpan data &off (tc * 4)
                let ls = MemoryMarshal.Cast<byte, int>(takeSpan data &off (lt * 4))
                let la = MemoryMarshal.Cast<byte, int>(takeSpan data &off (lt * 4))
                let spb = takeSpan data &off sb
                let cl = MemoryMarshal.Cast<byte, PhgClosureEnvLayout>(takeSpan data &off (cc * 28))
                let sw = MemoryMarshal.Cast<byte, PhgSrtpWitness>(takeSpan data &off (sc * 16))
                let cabSpan = MemoryMarshal.Cast<byte, PhgCallableEntry>(takeSpan data &off (cab * 24))
                let cfrSpan = MemoryMarshal.Cast<byte, PhgContinuationFrame>(takeSpan data &off (cfr * 32))
                let cslSpan = MemoryMarshal.Cast<byte, PhgContinuationSlot>(takeSpan data &off (csl * 20))
                let efrSpan = MemoryMarshal.Cast<byte, PhgEagerFrontier>(takeSpan data &off (efr * 16))
                let mplSpan = MemoryMarshal.Cast<byte, PhgMatchPlan>(takeSpan data &off (mpl * 24))
                let dndSpan = MemoryMarshal.Cast<byte, PhgDecisionNode>(takeSpan data &off (dnd * 24))
                let rgSpan = MemoryMarshal.Cast<byte, PhgRegionDescriptor>(takeSpan data &off (rgc * 24))
                let copSpan = MemoryMarshal.Cast<byte, PhgCollectionOp>(takeSpan data &off (cop * 24))
                let obSpan = MemoryMarshal.Cast<byte, PhgObligation>(takeSpan data &off (obc * 32))
                let ctSpan =
                    if ctc > 0 && off + align8 (ctc * 24) <= total then
                        MemoryMarshal.Cast<byte, PhgContractEntry>(takeSpan data &off (ctc * 24))
                    else ReadOnlySpan<PhgContractEntry>.Empty
                view <- PhgRevisionView(
                    revId, fp, sn, n, nk, par, scArr, rf, nt, esc, dem, plc, ssa, rch, rv, intr, spid, nm,
                    edg, tk, ls, la, spb, cl, sw,
                    cabSpan, cfrSpan, cslSpan, efrSpan, mplSpan, dndSpan, rgSpan, copSpan, obSpan,
                    ctSpan, schemaVer, featureFlags)
                Ok ()
