module Fidelity.PHG.PhgBehavioralStores

open System
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open Fidelity.PHG.PhgTypeStore
open Fidelity.PHG.PhgPhysicalStores

// ============================================================================
// 1. Callables, Currying & Partial Application Store (Pass B1)
// ============================================================================

/// Settled physical callable carrier kind (1 byte).
module PhgCallableCarrier =
    let [<Literal>] DirectFnPtr     = 0uy
    let [<Literal>] ClosurePair     = 1uy
    let [<Literal>] PartialApp      = 2uy
    let [<Literal>] IndirectSlot    = 3uy
    let [<Literal>] IntrinsicDirect = 4uy

module PhgCallableFlags =
    let [<Literal>] None           = 0uy
    let [<Literal>] IsRecursive    = 1uy
    let [<Literal>] IsHigherOrder  = 2uy
    let [<Literal>] EscapesScope   = 4uy
    let [<Literal>] OverApplied    = 8uy

/// Flat 24-byte callable settlement record (zero heap alloc, zero Map).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgCallableEntry =
    val NodeId: int
    val TargetFuncNodeId: int   // Resolved underlying Binding/Lambda NodeId (-1 if indirect/intrinsic)
    val ClosureEnvId: int       // Index into PhgLayoutStore.ClosureLayouts (-1 if stateless)
    val ArityAndApplied: int    // bits 0..15: Arity, bits 16..31: AppliedArgs
    val CarrierAndFlags: int    // bits 0..7: PhgCallableCarrier, bits 8..15: PhgCallableFlags
    val ReturnTypeId: int
    new(nodeId: int, targetFuncNodeId: int, closureEnvId: int, arity: int, appliedArgs: int, carrier: byte, flags: byte, returnTypeId: int) =
        { NodeId = nodeId
          TargetFuncNodeId = targetFuncNodeId
          ClosureEnvId = closureEnvId
          ArityAndApplied = (arity &&& 0xFFFF) ||| ((appliedArgs &&& 0xFFFF) <<< 16)
          CarrierAndFlags = int carrier ||| (int flags <<< 8)
          ReturnTypeId = returnTypeId }
    member inline this.Arity : int = this.ArityAndApplied &&& 0xFFFF
    member inline this.AppliedArgs : int = (this.ArityAndApplied >>> 16) &&& 0xFFFF
    member inline this.Carrier : byte = byte (this.CarrierAndFlags &&& 0xFF)
    member inline this.Flags : byte = byte ((this.CarrierAndFlags >>> 8) &&& 0xFF)

/// Pooled flat SoA callable settlement store (O(1) Reset!).
[<Sealed>]
type PhgCallableStore(?initialCap: int) =
    let mutable entries = GC.AllocateUninitializedArray<PhgCallableEntry>(max 64 (defaultArg initialCap 128))
    let mutable count = 0

    member _.Entries = entries
    member _.Count = count
    member _.Reset() = count <- 0

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.Add(entry: PhgCallableEntry) : int =
        let id = count
        if id >= entries.Length then
            let next = GC.AllocateUninitializedArray<PhgCallableEntry>(entries.Length * 2)
            Array.Copy(entries, 0, next, 0, count)
            entries <- next
        entries.[id] <- entry
        count <- id + 1
        id

// ============================================================================
// 2. Continuations, Sequences, Lazy & Explicit Demand Store (Pass B2)
//    Layout verified by `PhgInvariants.continuation_frame_layout_wf`!
// ============================================================================

module PhgContinuationKind =
    let [<Literal>] SeqStateMachine = 0uy
    let [<Literal>] LazyThunk       = 1uy
    let [<Literal>] AsyncMachine    = 2uy

module PhgContSlotKind =
    let [<Literal>] StateTag      = 0uy
    let [<Literal>] CurrentValue  = 1uy
    let [<Literal>] CaptureScalar = 2uy
    let [<Literal>] CaptureSlice  = 3uy
    let [<Literal>] CaptureAddr   = 4uy
    let [<Literal>] NestedFrame   = 5uy

module PhgFrontierKind =
    let [<Literal>] Expression = 0uy
    let [<Literal>] Binding    = 1uy
    let [<Literal>] Return     = 2uy
    let [<Literal>] UnitVoid   = 3uy

/// Verification condition discharge bitmask for delimited continuation frames (`spec/dcont-representation.md §4`).
module PhgContVcFlags =
    let [<Literal>] None    = 0uy
    let [<Literal>] VcExt   = 1uy   // Frame extent E equals packed slot size + alignment padding
    let [<Literal>] VcState = 2uy   // Discriminant in [0..N+1] and transitions strictly bounded
    let [<Literal>] VcAcc   = 4uy   // Segment k reads only slots present in live(k)
    let [<Literal>] VcDom   = 8uy   // Every read slot is dominated by a prior write on all paths
    let [<Literal>] VcOne   = 16uy  // One-shot invariant: terminal/resumed frame rejects re-resume
    let [<Literal>] VcAll   = 31uy

/// Flat 24-byte delimited continuation cut descriptor (`spec/dcont-representation.md §3`).
/// Represents graph structure (no continuation dialect ops above witness boundary):
/// cut site, state discriminant, enclosing delimiter edge, live-across slot bitmask, and discharged VCs.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgContCut =
    val FrameIdx: int
    val CutNodeG: int
    val StateId: int
    val DelimiterNodeG: int
    val LiveSlotMask: uint64
    val VcFlags: byte
    new(frameIdx: int, cutNodeG: int, stateId: int, delimiterNodeG: int, liveSlotMask: uint64, vcFlags: byte) =
        { FrameIdx = frameIdx
          CutNodeG = cutNodeG
          StateId = stateId
          DelimiterNodeG = delimiterNodeG
          LiveSlotMask = liveSlotMask
          VcFlags = vcFlags }

/// Flat 32-byte continuation frame descriptor (4-byte StateTag at offset 0 + aligned payload slots).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgContinuationFrame =
    val OwnerNodeId: int
    val EnrichmentNodeId: int
    val KindAndStates: int      // bits 0..7: PhgContinuationKind, bits 8..31: StateCount
    val TotalBytes: int
    val AlignBytes: int
    val SlotStart: int
    val SlotCount: int
    val ElemTypeId: int
    new(ownerNodeId: int, enrichmentNodeId: int, kind: byte, stateCount: int, totalBytes: int, alignBytes: int, slotStart: int, slotCount: int, elemTypeId: int) =
        { OwnerNodeId = ownerNodeId
          EnrichmentNodeId = enrichmentNodeId
          KindAndStates = int kind ||| (stateCount <<< 8)
          TotalBytes = totalBytes
          AlignBytes = alignBytes
          SlotStart = slotStart
          SlotCount = slotCount
          ElemTypeId = elemTypeId }
    member inline this.Kind : byte = byte (this.KindAndStates &&& 0xFF)
    member inline this.StateCount : int = this.KindAndStates >>> 8

/// Flat 20-byte ABI-aligned slot inside a continuation frame.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgContinuationSlot =
    val SourceNodeId: int
    val ByteOffset: int
    val ByteSize: int
    val AlignBytes: int
    val KindAndFlags: int       // bits 0..7: PhgContSlotKind, bit 8: isCapture
    new(sourceNodeId: int, byteOffset: int, byteSize: int, alignBytes: int, slotKind: byte, isCapture: bool) =
        { SourceNodeId = sourceNodeId
          ByteOffset = byteOffset
          ByteSize = byteSize
          AlignBytes = alignBytes
          KindAndFlags = int slotKind ||| (if isCapture then 256 else 0) }
    member inline this.SlotKind : byte = byte (this.KindAndFlags &&& 0xFF)
    member inline this.IsCapture : bool = (this.KindAndFlags &&& 256) <> 0

/// Flat 16-byte explicit `eager` demand frontier descriptor.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgEagerFrontier =
    val EagerNodeId: int
    val OperandNodeId: int
    val KindAndFlags: int       // bits 0..7: PhgFrontierKind
    val OperandTypeId: int
    new(eagerNodeId: int, operandNodeId: int, frontierKind: byte, operandTypeId: int) =
        { EagerNodeId = eagerNodeId
          OperandNodeId = operandNodeId
          KindAndFlags = int frontierKind
          OperandTypeId = operandTypeId }
    member inline this.FrontierKind : byte = byte (this.KindAndFlags &&& 0xFF)

/// Pooled flat SoA continuation frame & demand frontier store (O(1) Reset!).
[<Sealed>]
type PhgContinuationStore(?initialFrames: int) =
    let initF = max 32 (defaultArg initialFrames 64)
    let mutable frames = GC.AllocateUninitializedArray<PhgContinuationFrame> initF
    let mutable frameCount = 0
    let mutable slots = GC.AllocateUninitializedArray<PhgContinuationSlot>(initF * 4)
    let mutable slotCount = 0
    let mutable frontiers = GC.AllocateUninitializedArray<PhgEagerFrontier> initF
    let mutable frontierCount = 0
    let mutable cuts = GC.AllocateUninitializedArray<PhgContCut> initF
    let mutable cutCount = 0

    member _.Frames = frames
    member _.FrameCount = frameCount
    member _.Slots = slots
    member _.SlotCount = slotCount
    member _.Frontiers = frontiers
    member _.FrontierCount = frontierCount
    member _.Cuts = cuts
    member _.CutCount = cutCount

    member _.Reset() =
        frameCount <- 0
        slotCount <- 0
        frontierCount <- 0
        cutCount <- 0

    member private _.EnsureSlotCap(need: int) =
        if slots.Length < need then
            let mutable cap = max need (slots.Length * 2)
            let next = GC.AllocateUninitializedArray<PhgContinuationSlot> cap
            Array.Copy(slots, 0, next, 0, slotCount)
            slots <- next

    /// Allocate a continuation frame starting with the 4-byte StateTag header (offset 0),
    /// followed by aligned `CurrentValue` (if non-void) and captured/local slots per `continuation_frame_layout_wf`.
    member this.AddFrame(ownerNodeId: int, enrichNodeId: int, kind: byte, stateCount: int, elemTypeId: int,
                         layouts: PhgLayoutStore, ts: PhgTypeStore,
                         slotSources: ReadOnlySpan<int>, slotTypes: ReadOnlySpan<int>, slotIsCap: ReadOnlySpan<byte>) : int =
        let extraN = slotSources.Length
        let struct (elemSz, elemAl) =
            if elemTypeId >= 0 then layouts.ComputeTypeLayout(ts, elemTypeId, 0)
            else struct (0, 1)
        let hasElem = elemSz > 0
        let totalSlots = 1 + (if hasElem then 1 else 0) + extraN
        let sStart = slotCount
        this.EnsureSlotCap(sStart + totalSlots)

        // Slot 0: 4-byte int32 StateTag at byte offset 0
        slots.[sStart] <- PhgContinuationSlot(ownerNodeId, 0, 4, 4, PhgContSlotKind.StateTag, false)
        let mutable curSlot = sStart + 1
        let mutable off = 4
        let mutable maxAl = 4

        if hasElem then
            let al = max 1 elemAl
            off <- alignUp off al
            slots.[curSlot] <- PhgContinuationSlot(ownerNodeId, off, elemSz, al, PhgContSlotKind.CurrentValue, false)
            curSlot <- curSlot + 1
            off <- off + elemSz
            if al > maxAl then maxAl <- al

        for i = 0 to extraN - 1 do
            let st = slotTypes.[i]
            let struct (rawSz, rawAl) = layouts.ComputeTypeLayout(ts, st, 0)
            let sz = max 1 rawSz
            let al = max 1 rawAl
            let sk =
                let tk = ts.KindOf(st)
                if tk = PhgTypeKind.String || tk = PhgTypeKind.Array || tk = PhgTypeKind.ByteArray then PhgContSlotKind.CaptureSlice
                else PhgContSlotKind.CaptureScalar
            off <- alignUp off al
            slots.[curSlot] <- PhgContinuationSlot(slotSources.[i], off, sz, al, sk, slotIsCap.[i] <> 0uy)
            curSlot <- curSlot + 1
            off <- off + sz
            if al > maxAl then maxAl <- al

        slotCount <- curSlot
        let totalBytes = alignUp off maxAl
        let id = frameCount
        if id >= frames.Length then
            let next = GC.AllocateUninitializedArray<PhgContinuationFrame>(frames.Length * 2)
            Array.Copy(frames, 0, next, 0, frameCount)
            frames <- next
        frames.[id] <- PhgContinuationFrame(ownerNodeId, enrichNodeId, kind, stateCount, totalBytes, maxAl, sStart, curSlot - sStart, elemTypeId)
        frameCount <- id + 1
        id

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.AddFrontier(f: PhgEagerFrontier) : int =
        let id = frontierCount
        if id >= frontiers.Length then
            let next = GC.AllocateUninitializedArray<PhgEagerFrontier>(frontiers.Length * 2)
            Array.Copy(frontiers, 0, next, 0, frontierCount)
            frontiers <- next
        frontiers.[id] <- f
        frontierCount <- id + 1
        id

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.AddCut(c: PhgContCut) : int =
        let id = cutCount
        if id >= cuts.Length then
            let next = GC.AllocateUninitializedArray<PhgContCut>(cuts.Length * 2)
            Array.Copy(cuts, 0, next, 0, cutCount)
            cuts <- next
        cuts.[id] <- c
        cutCount <- id + 1
        id

// ============================================================================
// 3. Decision-Tree Pattern Matching Store (Pass B3)
//    Exhaustiveness verified by `PhgInvariants.decision_tree_exhaustive_sound`!
// ============================================================================

module PhgDecisionKind =
    let [<Literal>] SwitchTag  = 0uy
    let [<Literal>] SwitchInt  = 1uy
    let [<Literal>] SwitchBool = 2uy
    let [<Literal>] SwitchStr  = 3uy
    let [<Literal>] GuardCheck = 4uy
    let [<Literal>] LeafBody   = 5uy
    let [<Literal>] TrapFail   = 6uy

module PhgMatchFlags =
    let [<Literal>] None          = 0
    let [<Literal>] IsExhaustive  = 1
    let [<Literal>] HasGuards     = 2
    let [<Literal>] HasWildcard   = 4
    let [<Literal>] IsUnionSwitch = 8
    let [<Literal>] IsOption      = 16
    let [<Literal>] IsResult      = 32

/// Flat 24-byte compiled match plan header.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgMatchPlan =
    val MatchNodeId: int
    val EnrichmentNodeId: int
    val RootDecisionIdx: int
    val DecisionCount: int
    val ScrutineeTypeId: int
    val Flags: int
    new(matchNodeId, enrichmentNodeId, rootDecisionIdx, decisionCount, scrutineeTypeId, flags) =
        { MatchNodeId = matchNodeId; EnrichmentNodeId = enrichmentNodeId
          RootDecisionIdx = rootDecisionIdx; DecisionCount = decisionCount
          ScrutineeTypeId = scrutineeTypeId; Flags = flags }
    member inline this.IsExhaustive : bool = (this.Flags &&& PhgMatchFlags.IsExhaustive) <> 0
    member inline this.HasGuards : bool = (this.Flags &&& PhgMatchFlags.HasGuards) <> 0
    member inline this.HasWildcard : bool = (this.Flags &&& PhgMatchFlags.HasWildcard) <> 0

/// Flat 24-byte arena-indexed decision-tree node (zero heap AST objects!).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgDecisionNode =
    val KindAndFlags: int   // bits 0..7: PhgDecisionKind
    val ScrutineeNodeId: int
    val TestValueOrTag: int // Tag ordinal, int literal, bool (0/1), or StringPoolId
    val TrueTarget: int     // DecisionNode idx (for Switch/Guard) or arm body NodeId (for LeafBody)
    val FalseTarget: int    // Fallback DecisionNode idx (-1 if none)
    val GuardNodeId: int    // Guard expr NodeId (for GuardCheck) or -1
    new(kind: byte, scrutineeNodeId: int, testValueOrTag: int, trueTarget: int, falseTarget: int, guardNodeId: int) =
        { KindAndFlags = int kind
          ScrutineeNodeId = scrutineeNodeId
          TestValueOrTag = testValueOrTag
          TrueTarget = trueTarget
          FalseTarget = falseTarget
          GuardNodeId = guardNodeId }
    member inline this.Kind : byte = byte (this.KindAndFlags &&& 0xFF)

/// Pooled flat SoA decision-tree store (O(1) Reset!).
[<Sealed>]
type PhgDecisionStore(?initialPlans: int) =
    let initP = max 32 (defaultArg initialPlans 64)
    let mutable plans = GC.AllocateUninitializedArray<PhgMatchPlan> initP
    let mutable planCount = 0
    let mutable nodes = GC.AllocateUninitializedArray<PhgDecisionNode>(initP * 4)
    let mutable nodeCount = 0

    member _.Plans = plans
    member _.PlanCount = planCount
    member _.Nodes = nodes
    member _.NodeCount = nodeCount

    member _.Reset() =
        planCount <- 0
        nodeCount <- 0

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.AddNode(n: PhgDecisionNode) : int =
        let id = nodeCount
        if id >= nodes.Length then
            let next = GC.AllocateUninitializedArray<PhgDecisionNode>(nodes.Length * 2)
            Array.Copy(nodes, 0, next, 0, nodeCount)
            nodes <- next
        nodes.[id] <- n
        nodeCount <- id + 1
        id

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.AddPlan(p: PhgMatchPlan) : int =
        let id = planCount
        if id >= plans.Length then
            let next = GC.AllocateUninitializedArray<PhgMatchPlan>(plans.Length * 2)
            Array.Copy(plans, 0, next, 0, planCount)
            plans <- next
        plans.[id] <- p
        planCount <- id + 1
        id

// ============================================================================
// 4. Escape-Driven Region & Behavioral Collection Store (Pass B4)
//    Region non-dangling verified by `PhgInvariants.region_interval_well_nested`!
// ============================================================================

module PhgRegionFlags =
    let [<Literal>] None                = 0
    let [<Literal>] StackAllocaEligible = 1
    let [<Literal>] HasDynamicAlloc     = 2
    let [<Literal>] EscapesParent       = 4

module PhgCollectionOpKind =
    let [<Literal>] OptionMap          = 0uy
    let [<Literal>] OptionBind         = 1uy
    let [<Literal>] OptionDefaultValue = 2uy
    let [<Literal>] OptionDefaultWith  = 3uy
    let [<Literal>] OptionOrElse       = 4uy
    let [<Literal>] OptionIterFold     = 5uy
    let [<Literal>] ResultMap          = 6uy
    let [<Literal>] ResultBind         = 7uy
    let [<Literal>] ResultMapError     = 8uy
    let [<Literal>] ArrayAlloc         = 9uy
    let [<Literal>] ArrayLength        = 10uy
    let [<Literal>] ArrayIndexGet      = 11uy
    let [<Literal>] ArrayIndexSet      = 12uy
    let [<Literal>] StringSlice        = 13uy
    let [<Literal>] StringLength       = 14uy
    let [<Literal>] SeqCombinator      = 15uy
    let [<Literal>] ListCombinator     = 16uy

/// Flat 24-byte escape-driven lifetime region descriptor.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgRegionDescriptor =
    val ScopeNodeId: int
    val EnrichmentNodeId: int
    val ParentRegionId: int
    val StaticByteBudget: int
    val AllocCount: int
    val Flags: int
    new(scopeNodeId, enrichmentNodeId, parentRegionId, staticByteBudget, allocCount, flags) =
        { ScopeNodeId = scopeNodeId; EnrichmentNodeId = enrichmentNodeId
          ParentRegionId = parentRegionId; StaticByteBudget = staticByteBudget
          AllocCount = allocCount; Flags = flags }
    member inline this.StackAllocaEligible : bool = (this.Flags &&& PhgRegionFlags.StackAllocaEligible) <> 0
    member inline this.EscapesParent : bool = (this.Flags &&& PhgRegionFlags.EscapesParent) <> 0

/// Flat 24-byte lowered behavioral collection operation descriptor.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgCollectionOp =
    val SiteNodeId: int
    val ReceiverNodeId: int
    val CallbackOrIndexNodeId: int
    val GuardNodeId: int    // BoundsGuard enrichment NodeId (-1 when statically proved safe)
    val OpAndFlags: int     // bits 0..7: PhgCollectionOpKind, bit 8: BoundsProvenSafe
    val ElemTypeId: int
    new(siteNodeId: int, receiverNodeId: int, callbackOrIndexNodeId: int, guardNodeId: int, opKind: byte, boundsProvenSafe: bool, elemTypeId: int) =
        { SiteNodeId = siteNodeId
          ReceiverNodeId = receiverNodeId
          CallbackOrIndexNodeId = callbackOrIndexNodeId
          GuardNodeId = guardNodeId
          OpAndFlags = int opKind ||| (if boundsProvenSafe then 256 else 0)
          ElemTypeId = elemTypeId }
    member inline this.OpKind : byte = byte (this.OpAndFlags &&& 0xFF)
    member inline this.BoundsProvenSafe : bool = (this.OpAndFlags &&& 256) <> 0

/// Pooled flat SoA region & collection-op store (O(1) Reset!).
[<Sealed>]
type PhgRegionStore(?initialCap: int) =
    let initC = max 32 (defaultArg initialCap 64)
    let mutable regions = GC.AllocateUninitializedArray<PhgRegionDescriptor> initC
    let mutable regionCount = 0
    let mutable ops = GC.AllocateUninitializedArray<PhgCollectionOp>(initC * 2)
    let mutable opCount = 0

    member _.Regions = regions
    member _.RegionCount = regionCount
    member _.Ops = ops
    member _.OpCount = opCount

    member _.Reset() =
        regionCount <- 0
        opCount <- 0

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.AddRegion(r: PhgRegionDescriptor) : int =
        let id = regionCount
        if id >= regions.Length then
            let next = GC.AllocateUninitializedArray<PhgRegionDescriptor>(regions.Length * 2)
            Array.Copy(regions, 0, next, 0, regionCount)
            regions <- next
        regions.[id] <- r
        regionCount <- id + 1
        id

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.AddOp(op: PhgCollectionOp) : int =
        let id = opCount
        if id >= ops.Length then
            let next = GC.AllocateUninitializedArray<PhgCollectionOp>(ops.Length * 2)
            Array.Copy(ops, 0, next, 0, opCount)
            ops <- next
        ops.[id] <- op
        opCount <- id + 1
        id

// ============================================================================
// 5. Compact Proof Obligations & Zero-Alloc Streaming SMT-LIB2 Emitter (Pass B5)
// ============================================================================

module PhgObligationKind =
    let [<Literal>] RangeBounds         = 0uy
    let [<Literal>] ArrayIndexBounds    = 1uy
    let [<Literal>] DivisorNonZero      = 2uy
    let [<Literal>] MatchExhaustive     = 3uy
    let [<Literal>] RegionLifetime      = 4uy
    let [<Literal>] MeasureConsistency  = 5uy
    let [<Literal>] NonNullHandle       = 6uy
    let [<Literal>] BitwiseBounds       = 7uy
    let [<Literal>] RealRangeBounds        = 8uy
    let [<Literal>] NonlinearRealBounds    = 9uy
    let [<Literal>] FractionalConservation = 10uy
    let [<Literal>] FracValueDischarge     = 11uy
    let [<Literal>] ContractCheck          = 12uy

    let name (kind: byte) : string =
        match kind with
        | 0uy -> "RangeBounds"
        | 1uy -> "ArrayIndexBounds"
        | 2uy -> "DivisorNonZero"
        | 3uy -> "MatchExhaustive"
        | 4uy -> "RegionLifetime"
        | 5uy -> "MeasureConsistency"
        | 6uy -> "NonNullHandle"
        | 7uy -> "BitwiseBounds"
        | 8uy -> "RealRangeBounds"
        | 9uy -> "NonlinearRealBounds"
        | 10uy -> "FractionalConservation"
        | 11uy -> "FracValueDischarge"
        | 12uy -> "ContractCheck"
        | _   -> "Obligation"

module PhgObligationStatus =
    let [<Literal>] DischargedStatically = 0uy
    let [<Literal>] PendingSolver        = 1uy
    let [<Literal>] Violated             = 2uy
    let [<Literal>] DischargedBySolver   = 3uy

/// Flat 32-byte naturally aligned proof obligation row (zero heap strings!).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgObligation =
    val LoBound: int64
    val HiBound: int64
    val Id: int
    val SiteNodeId: int
    val KindAndStatus: int // bits 0..7: PhgObligationKind, bits 8..15: PhgObligationStatus
    val AuxBits: int       // Target bit width or auxiliary node ID
    new(id: int, siteNodeId: int, kind: byte, status: byte, loBound: int64, hiBound: int64, auxBits: int) =
        { LoBound = loBound
          HiBound = hiBound
          Id = id
          SiteNodeId = siteNodeId
          KindAndStatus = int kind ||| (int status <<< 8)
          AuxBits = auxBits }
    member inline this.Kind : byte = byte (this.KindAndStatus &&& 0xFF)
    member inline this.Status : byte = byte ((this.KindAndStatus >>> 8) &&& 0xFF)
    member inline this.IsDischarged : bool =
        let s = this.Status
        s = PhgObligationStatus.DischargedStatically || s = PhgObligationStatus.DischargedBySolver
    member this.AnchorName : string = "ob_" + string this.Id

/// Pooled flat SoA proof obligation store (O(1) Reset!).
[<Sealed>]
type PhgObligationStore(?initialCap: int) =
    let mutable items = GC.AllocateUninitializedArray<PhgObligation>(max 64 (defaultArg initialCap 128))
    let mutable count = 0
    let mutable dischargedCount = 0
    let mutable pendingCount = 0
    let mutable violatedCount = 0

    member _.Items = items
    member _.Count = count
    member _.DischargedCount = dischargedCount
    member _.PendingCount = pendingCount
    member _.ViolatedCount = violatedCount

    member _.Reset() =
        count <- 0
        dischargedCount <- 0
        pendingCount <- 0
        violatedCount <- 0

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.Add(siteNodeId: int, kind: byte, status: byte, loBound: int64, hiBound: int64, auxBits: int) : int =
        let id = count
        if id >= items.Length then
            let next = GC.AllocateUninitializedArray<PhgObligation>(items.Length * 2)
            Array.Copy(items, 0, next, 0, count)
            items <- next
        items.[id] <- PhgObligation(id, siteNodeId, kind, status, loBound, hiBound, auxBits)
        count <- id + 1
        match status with
        | PhgObligationStatus.DischargedStatically
        | PhgObligationStatus.DischargedBySolver -> dischargedCount <- dischargedCount + 1
        | PhgObligationStatus.PendingSolver -> pendingCount <- pendingCount + 1
        | _ -> violatedCount <- violatedCount + 1
        id

    /// Record a settled solver status into the PHG store above the witness boundary.
    member _.SetStatus(id: int, newStatus: byte) : unit =
        if id >= 0 && id < count then
            let cur = items.[id]
            let oldStatus = cur.Status
            if oldStatus <> newStatus then
                match oldStatus with
                | PhgObligationStatus.DischargedStatically
                | PhgObligationStatus.DischargedBySolver -> dischargedCount <- dischargedCount - 1
                | PhgObligationStatus.PendingSolver -> pendingCount <- pendingCount - 1
                | _ -> violatedCount <- violatedCount - 1
                match newStatus with
                | PhgObligationStatus.DischargedStatically
                | PhgObligationStatus.DischargedBySolver -> dischargedCount <- dischargedCount + 1
                | PhgObligationStatus.PendingSolver -> pendingCount <- pendingCount + 1
                | _ -> violatedCount <- violatedCount + 1
                items.[id] <- PhgObligation(cur.Id, cur.SiteNodeId, cur.Kind, newStatus, cur.LoBound, cur.HiBound, cur.AuxBits)

/// Zero-string-concatenation streaming UTF-8 SMT-LIB2 emitter compatible with
/// `Composer`'s `Core.ProofDispatch` (`; solver scope`, `(reset)`, `cvc5 --lang=smt2`).
module PhgSmtEmitter =
    let private ensureBuf (buf: byref<byte[]>) (pos: int) (extra: int) =
        if pos + extra > buf.Length then
            let mutable cap = max (pos + extra) (buf.Length * 2)
            let next = GC.AllocateUninitializedArray<byte> cap
            Buffer.BlockCopy(buf, 0, next, 0, pos)
            buf <- next

    let private writeAscii (buf: byref<byte[]>) (pos: byref<int>) (lit: byte[]) =
        ensureBuf &buf pos lit.Length
        Buffer.BlockCopy(lit, 0, buf, pos, lit.Length)
        pos <- pos + lit.Length

    let private writeInt64 (buf: byref<byte[]>) (pos: byref<int>) (v: int64) =
        ensureBuf &buf pos 28
        if v < 0L then
            buf.[pos] <- '('B; buf.[pos + 1] <- '-'B; buf.[pos + 2] <- ' 'B
            pos <- pos + 3
            let mutable written = 0
            // Avoid Int64.MinValue negation overflow
            if v = Int64.MinValue then
                let s = "9223372036854775808"B
                Buffer.BlockCopy(s, 0, buf, pos, s.Length)
                pos <- pos + s.Length
            else
                System.Buffers.Text.Utf8Formatter.TryFormat(-v, Span<byte>(buf, pos, buf.Length - pos), &written) |> ignore
                pos <- pos + written
            buf.[pos] <- ')'B
            pos <- pos + 1
        else
            let mutable written = 0
            System.Buffers.Text.Utf8Formatter.TryFormat(v, Span<byte>(buf, pos, buf.Length - pos), &written) |> ignore
            pos <- pos + written

    let inline private isReachableSite (reachable: uint64[]) (totalNodeCount: int) (siteNodeId: int) : bool =
        if isNull reachable then true
        elif siteNodeId < 0 then true
        elif siteNodeId >= totalNodeCount then false
        else
            let w = siteNodeId >>> 6
            w < reachable.Length && ((reachable.[w] &&& (1UL <<< (siteNodeId &&& 63))) <> 0UL)

    /// Select the tightest decidable Tier-2 cvc5 SMT-LIB2 logic fragment for an obligation.
    /// Integer arithmetic and width coverage stay in exact `QF_LIA` so verdicts survive target width changes.
    let selectLogic (ob: PhgObligation) : string =
        match ob.Kind with
        | PhgObligationKind.BitwiseBounds -> "QF_BV"
        | PhgObligationKind.RealRangeBounds
        | PhgObligationKind.FractionalConservation -> "QF_LRA"
        | PhgObligationKind.NonlinearRealBounds -> "QF_NRA"
        | _ -> "QF_LIA"

    /// Canonical premise-keyed identity for an obligation, independent of `Id`, `SiteNodeId`,
    /// source file path, and target pointer width (RFC 0004 Incremental.v / Width.v).
    /// Two compilations with identical `(logic, kind, lo, hi, aux)` share one cached verdict safely.
    let canonicalObligationKey (ob: PhgObligation) : string =
        let logic = selectLogic ob
        let kindName = PhgObligationKind.name ob.Kind
        let hasBounds = ob.LoBound <= ob.HiBound
        if hasBounds then $"{logic}|{kindName}|[{ob.LoBound},{ob.HiBound}]|aux={ob.AuxBits}"
        else $"{logic}|{kindName}|unbounded|aux={ob.AuxBits}"

    let private writeRealInt64 (buf: byref<byte[]>) (pos: byref<int>) (v: int64) =
        if v < 0L then
            writeAscii &buf &pos "(- "B
            writeInt64 &buf &pos (if v = Int64.MinValue then Int64.MaxValue else -v)
            writeAscii &buf &pos ".0)"B
        else
            writeInt64 &buf &pos v
            writeAscii &buf &pos ".0"B

    let private writeSignedBv64 (buf: byref<byte[]>) (pos: byref<int>) (v: int64) =
        if v >= 0L then
            writeAscii &buf &pos "(_ bv"B
            writeInt64 &buf &pos v
            writeAscii &buf &pos " 64)"B
        elif v = Int64.MinValue then
            writeAscii &buf &pos "#x8000000000000000"B
        else
            writeAscii &buf &pos "(bvneg (_ bv"B
            writeInt64 &buf &pos (-v)
            writeAscii &buf &pos " 64))"B

    let private writeSingleObligation (ob: PhgObligation) (buf: byref<byte[]>) (pos: byref<int>) =
        writeAscii &buf &pos "; solver scope ob_"B
        writeInt64 &buf &pos (int64 ob.Id)
        writeAscii &buf &pos " site="B
        writeInt64 &buf &pos (int64 ob.SiteNodeId)
        match ob.Kind with
        | PhgObligationKind.BitwiseBounds ->
            let bw = if ob.AuxBits = 8 || ob.AuxBits = 16 || ob.AuxBits = 32 || ob.AuxBits = 64 then ob.AuxBits else 64
            writeAscii &buf &pos "\n(reset)\n(set-logic QF_BV)\n(declare-const x (_ BitVec 64))\n"B
            if ob.LoBound <= ob.HiBound then
                writeAscii &buf &pos "(assert (and (bvsge x "B
                writeSignedBv64 &buf &pos ob.LoBound
                writeAscii &buf &pos ") (bvsle x "B
                writeSignedBv64 &buf &pos ob.HiBound
                writeAscii &buf &pos ")))\n"B
            writeAscii &buf &pos "(assert (or (bvslt x (_ bv0 64)) (bvsge x (_ bv"B
            writeInt64 &buf &pos (int64 bw)
            writeAscii &buf &pos " 64))))\n(check-sat)\n"B
        | PhgObligationKind.RealRangeBounds ->
            writeAscii &buf &pos "\n(reset)\n(set-logic QF_LRA)\n(declare-const x Real)\n"B
            if ob.LoBound <= ob.HiBound then
                writeAscii &buf &pos "(assert (and (>= x "B
                writeRealInt64 &buf &pos ob.LoBound
                writeAscii &buf &pos ") (<= x "B
                writeRealInt64 &buf &pos ob.HiBound
                writeAscii &buf &pos ")))\n"B
            if ob.AuxBits > 0 then
                // Micro-scaled finite range check (`numeric-selection.md` §9): |x| <= AuxBits * 1_000_000
                let limit = int64 ob.AuxBits * 1000000L
                writeAscii &buf &pos "(assert (or (< x (- "B
                writeInt64 &buf &pos limit
                writeAscii &buf &pos ".0)) (> x "B
                writeInt64 &buf &pos limit
                writeAscii &buf &pos ".0)))\n(check-sat)\n"B
            else
                writeAscii &buf &pos "(assert (= x 0.0))\n(check-sat)\n"B
        | PhgObligationKind.FractionalConservation ->
            // Separate QF_LRA fractional share conservation query (`spec/fractional-permissions.md` §3):
            // LoBound = returned share numerator, HiBound = returned share denominator (> 0).
            writeAscii &buf &pos "\n(reset)\n(set-logic QF_LRA)\n(declare-const share_num Real)\n(declare-const share_den Real)\n"B
            writeAscii &buf &pos "(assert (= share_num "B
            writeRealInt64 &buf &pos ob.LoBound
            writeAscii &buf &pos "))\n(assert (= share_den "B
            writeRealInt64 &buf &pos ob.HiBound
            writeAscii &buf &pos "))\n(assert (or (<= share_den 0.0) (not (= share_num share_den))))\n(check-sat)\n"B
        | PhgObligationKind.NonlinearRealBounds ->
            writeAscii &buf &pos "\n(reset)\n(set-logic QF_NRA)\n(declare-const x Real)\n"B
            if ob.LoBound <= ob.HiBound then
                writeAscii &buf &pos "(assert (and (>= x "B
                writeRealInt64 &buf &pos ob.LoBound
                writeAscii &buf &pos ") (<= x "B
                writeRealInt64 &buf &pos ob.HiBound
                writeAscii &buf &pos ")))\n"B
            writeAscii &buf &pos "(assert (< (* x x) 0.0))\n(check-sat)\n"B
        | _ ->
            writeAscii &buf &pos "\n(reset)\n(set-logic QF_LIA)\n(declare-const x Int)\n"B
            match ob.Kind with
            | PhgObligationKind.DivisorNonZero ->
                if ob.LoBound <= ob.HiBound then
                    writeAscii &buf &pos "(assert (and (>= x "B
                    writeInt64 &buf &pos ob.LoBound
                    writeAscii &buf &pos ") (<= x "B
                    writeInt64 &buf &pos ob.HiBound
                    writeAscii &buf &pos ")))\n"B
                writeAscii &buf &pos "(assert (= x 0))\n(check-sat)\n"B
            | PhgObligationKind.RangeBounds ->
                if ob.LoBound <= ob.HiBound then
                    writeAscii &buf &pos "(assert (and (>= x "B
                    writeInt64 &buf &pos ob.LoBound
                    writeAscii &buf &pos ") (<= x "B
                    writeInt64 &buf &pos ob.HiBound
                    writeAscii &buf &pos ")))\n"B
                let bw = ob.AuxBits &&& 0xFF
                let isSigned = (ob.AuxBits &&& 0x100) <> 0
                let minVal, maxVal =
                    if isSigned then
                        match bw with
                        | 8 -> -128L, 127L
                        | 16 -> -32768L, 32767L
                        | 32 -> int64 Int32.MinValue, int64 Int32.MaxValue
                        | _ -> Int64.MinValue, Int64.MaxValue
                    else
                        match bw with
                        | 8 -> 0L, 255L
                        | 16 -> 0L, 65535L
                        | 32 -> 0L, int64 UInt32.MaxValue
                        | _ -> 0L, Int64.MaxValue
                writeAscii &buf &pos "(assert (or (< x "B
                writeInt64 &buf &pos minVal
                writeAscii &buf &pos ") (> x "B
                writeInt64 &buf &pos maxVal
                writeAscii &buf &pos ")))\n(check-sat)\n"B
            | PhgObligationKind.ArrayIndexBounds ->
                if ob.LoBound <= ob.HiBound then
                    writeAscii &buf &pos "(assert (and (>= x "B
                    writeInt64 &buf &pos ob.LoBound
                    writeAscii &buf &pos ") (<= x "B
                    writeInt64 &buf &pos ob.HiBound
                    writeAscii &buf &pos ")))\n"B
                writeAscii &buf &pos "(assert (< x 0))\n(check-sat)\n"B
            | PhgObligationKind.RegionLifetime ->
                // Real QF_LIA lifetime ordering (`MemoryRegions.v`): reg_depth <= use_depth!
                // Violation query `(> reg_d use_d)` is unsat iff backing region outlives target use.
                if ob.AuxBits = 1 then
                    writeAscii &buf &pos "(declare-const reg_d Int)\n(declare-const use_d Int)\n(assert (= reg_d "B
                    writeInt64 &buf &pos ob.LoBound
                    writeAscii &buf &pos "))\n(assert (= use_d "B
                    writeInt64 &buf &pos ob.HiBound
                    writeAscii &buf &pos "))\n(assert (> reg_d use_d))\n(check-sat)\n"B
                else
                    writeAscii &buf &pos "(assert true)\n(check-sat)\n"B
            | PhgObligationKind.FracValueDischarge ->
                // Value-indexed fractional discharge (`spec/negative-and-fractional-types.md` §3):
                // AuxBits = 1: exact witness (v = LoBound, w = HiBound); query `(not (= v w))` is unsat iff v = w!
                if ob.AuxBits = 1 then
                    writeAscii &buf &pos "(declare-const v Int)\n(declare-const w Int)\n(assert (= v "B
                    writeInt64 &buf &pos ob.LoBound
                    writeAscii &buf &pos "))\n(assert (= w "B
                    writeInt64 &buf &pos ob.HiBound
                    writeAscii &buf &pos "))\n(assert (not (= v w)))\n(check-sat)\n"B
                else
                    writeAscii &buf &pos "(assert true)\n(check-sat)\n"B
            | PhgObligationKind.ContractCheck ->
                // RFC 0004 erasable contract check in exact Z (`QF_LIA`):
                // AuxBits = 1: proved interval/comparison witness (LoBound <= HiBound -> query `(> lo hi)` unsat)
                // AuxBits = 2: refuted witness -> `(assert true)` (sat)
                if ob.AuxBits = 1 then
                    writeAscii &buf &pos "(declare-const lhs Int)\n(declare-const rhs Int)\n(assert (= lhs "B
                    writeInt64 &buf &pos ob.LoBound
                    writeAscii &buf &pos "))\n(assert (= rhs "B
                    writeInt64 &buf &pos ob.HiBound
                    writeAscii &buf &pos "))\n(assert (> lhs rhs))\n(check-sat)\n"B
                else
                    writeAscii &buf &pos "(assert true)\n(check-sat)\n"B
            | _ ->
                // Unmodeled obligation kinds (MatchExhaustive, etc.) MUST NOT vacuously return unsat.
                writeAscii &buf &pos "(assert true)\n(check-sat)\n"B

    let private writeFilteredSmt2 (store: PhgObligationStore) (reachable: uint64[]) (totalNodeCount: int) (includeDischarged: bool) (buf: byref<byte[]>) : int =
        let mutable pos = 0
        let items = store.Items
        let n = store.Count
        for i = 0 to n - 1 do
            let ob = items.[i]
            if (includeDischarged || ob.Status <> PhgObligationStatus.DischargedStatically) && isReachableSite reachable totalNodeCount ob.SiteNodeId then
                writeSingleObligation ob &buf &pos
        pos

    /// Emit SMT-LIB2 scopes strictly for a chosen list of obligation indices (e.g. premise-cache misses).
    let emitSubsetSmt2Bytes (store: PhgObligationStore) (indices: int[]) : byte[] =
        let mutable buf = GC.AllocateUninitializedArray<byte>(max 256 (indices.Length * 160))
        let mutable pos = 0
        let items = store.Items
        for k = 0 to indices.Length - 1 do
            let idx = indices.[k]
            if idx >= 0 && idx < store.Count then
                writeSingleObligation items.[idx] &buf &pos
        if pos = buf.Length then buf
        else
            let exact = GC.AllocateUninitializedArray<byte> pos
            Buffer.BlockCopy(buf, 0, exact, 0, pos)
            exact

    /// Stream `(reset)`-isolated SMT-LIB2 obligations directly into `buf` (zero intermediate strings!).
    /// Returns total UTF-8 byte count written.
    let writeSmt2 (store: PhgObligationStore) (includeDischarged: bool) (buf: byref<byte[]>) : int =
        writeFilteredSmt2 store null 0 includeDischarged &buf

    /// Stream `(reset)`-isolated SMT-LIB2 obligations ONLY for nodes marked reachable in `reachable`!
    let writeReachableSmt2 (store: PhgObligationStore) (reachable: uint64[]) (totalNodeCount: int) (includeDischarged: bool) (buf: byref<byte[]>) : int =
        writeFilteredSmt2 store reachable totalNodeCount includeDischarged &buf

    /// Convenience helper returning an exact-sized UTF-8 SMT-LIB2 byte array.
    let emitSmt2Bytes (store: PhgObligationStore) (includeDischarged: bool) : byte[] =
        let mutable buf = GC.AllocateUninitializedArray<byte>(max 256 (store.Count * 128))
        let len = writeSmt2 store includeDischarged &buf
        if len = buf.Length then buf
        else
            let exact = GC.AllocateUninitializedArray<byte> len
            Buffer.BlockCopy(buf, 0, exact, 0, len)
            exact

    /// Convenience helper returning an exact-sized UTF-8 SMT-LIB2 byte array for reachable obligations only.
    let emitReachableSmt2Bytes (store: PhgObligationStore) (reachable: uint64[]) (totalNodeCount: int) (includeDischarged: bool) : byte[] =
        let mutable buf = GC.AllocateUninitializedArray<byte>(max 256 (min 4096 (store.Count * 128)))
        let len = writeReachableSmt2 store reachable totalNodeCount includeDischarged &buf
        if len = 0 then Array.empty
        elif len = buf.Length then buf
        else
            let exact = GC.AllocateUninitializedArray<byte> len
            Buffer.BlockCopy(buf, 0, exact, 0, len)
            exact
