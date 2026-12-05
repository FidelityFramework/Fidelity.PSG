module Fidelity.PHG.PhgScopeDelta

open System
open ClefArena.IncrementalArena
open Fidelity.PHG.PhgTypes

/// Scoped publication change kind aligned 1-to-1 with Fidelity.PSG.ScopedPublication.ScopeChange.
module PhgScopeChangeKind =
    let [<Literal>] Add     = 0uy
    let [<Literal>] Replace = 1uy
    let [<Literal>] Retire  = 2uy

/// Structural occurrence breadcrumb aligned with Fidelity.PSG.ScopedPublication.OccurrenceBreadcrumb.
[<Struct>]
type PhgOccurrenceBreadcrumb =
    val ParentScopeId: int
    val Port: byte
    val Ordinal: int
    val ByteStart: int
    val ByteEnd: int
    val Stamp: uint64
    new(parentScopeId, port, ordinal, byteStart, byteEnd, stamp) =
        { ParentScopeId = parentScopeId
          Port = port
          Ordinal = ordinal
          ByteStart = byteStart
          ByteEnd = byteEnd
          Stamp = stamp }

/// Single incremental scope delta emitted by declaration-island splice repair.
[<Struct>]
type PhgScopeDelta =
    val Kind: byte
    val OldOrdinal: int
    val NewOrdinal: int
    val OldNodeId: int
    val NewNodeId: int
    val Breadcrumb: PhgOccurrenceBreadcrumb
    new(kind, oldOrdinal, newOrdinal, oldNodeId, newNodeId, breadcrumb) =
        { Kind = kind
          OldOrdinal = oldOrdinal
          NewOrdinal = newOrdinal
          OldNodeId = oldNodeId
          NewNodeId = newNodeId
          Breadcrumb = breadcrumb }

/// Batch of incremental scope deltas linking an old source revision to a repaired revision.
[<Struct>]
type PhgDeltaBatch =
    val OldFingerprint: uint64
    val NewFingerprint: uint64
    val UsedIncremental: bool
    val UnchangedCount: int
    val Deltas: PhgScopeDelta[]
    new(oldFingerprint, newFingerprint, usedIncremental, unchangedCount, deltas) =
        { OldFingerprint = oldFingerprint
          NewFingerprint = newFingerprint
          UsedIncremental = usedIncremental
          UnchangedCount = unchangedCount
          Deltas = deltas }

/// Compute exact scoped publication deltas (`Add | Replace | Retire`) between `oldDoc` and `repair.Doc`.
/// For an incremental splice of `k` declarations in a file with `N` declarations, runs in O(N_islands)
/// (~100 ns) by combining existing DeclIsland.Stamp values rather than re-hashing the whole file!
let computeDelta (oldDoc: IncrementalDoc) (repair: IncrementalRepairResult) : PhgDeltaBatch =
    let oldIslands = oldDoc.Islands
    let newIslands = repair.Doc.Islands
    let mutable oldFp = 14695981039346656037UL
    for i = 0 to oldIslands.Length - 1 do oldFp <- (oldFp ^^^ oldIslands.[i].Stamp) * 1099511628211UL
    let mutable newFp = 14695981039346656037UL
    for i = 0 to newIslands.Length - 1 do newFp <- (newFp ^^^ newIslands.[i].Stamp) * 1099511628211UL
    let parentScopeId = max 0 (repair.Doc.Arena.NodeCount - 2) // Module/Namespace scope node

    if repair.UsedIncremental then
        let first = repair.FirstDirty
        let oldDirtyCnt = max 0 (repair.OldLastDirty - first + 1)
        let newDirtyCnt = max 0 (repair.NewLastDirty - first + 1)
        let shared = min oldDirtyCnt newDirtyCnt
        let deltas = ResizeArray<PhgScopeDelta>(max oldDirtyCnt newDirtyCnt)
        let mutable unchanged = first + max 0 (oldIslands.Length - (repair.OldLastDirty + 1))

        for k = 0 to shared - 1 do
            let oi = oldIslands.[first + k]
            let ni = newIslands.[first + k]
            if oi.Stamp = ni.Stamp && oi.Kind = ni.Kind then
                unchanged <- unchanged + 1
            else
                let bc = PhgOccurrenceBreadcrumb(parentScopeId, ni.Kind, first + k, ni.ByteStart, ni.ByteEnd, ni.Stamp)
                deltas.Add(PhgScopeDelta(PhgScopeChangeKind.Replace, first + k, first + k, oi.RootNode, ni.RootNode, bc))

        if newDirtyCnt > shared then
            for k = shared to newDirtyCnt - 1 do
                let ni = newIslands.[first + k]
                let bc = PhgOccurrenceBreadcrumb(parentScopeId, ni.Kind, first + k, ni.ByteStart, ni.ByteEnd, ni.Stamp)
                deltas.Add(PhgScopeDelta(PhgScopeChangeKind.Add, -1, first + k, -1, ni.RootNode, bc))
        elif oldDirtyCnt > shared then
            for k = shared to oldDirtyCnt - 1 do
                let oi = oldIslands.[first + k]
                let bc = PhgOccurrenceBreadcrumb(parentScopeId, oi.Kind, first + k, oi.ByteStart, oi.ByteEnd, oi.Stamp)
                deltas.Add(PhgScopeDelta(PhgScopeChangeKind.Retire, first + k, -1, oi.RootNode, -1, bc))

        PhgDeltaBatch(oldFp, newFp, true, unchanged, deltas.ToArray())
    else
        // Full fallback diff by island ordinal + Stamp
        let shared = min oldIslands.Length newIslands.Length
        let deltas = ResizeArray<PhgScopeDelta>(max oldIslands.Length newIslands.Length)
        let mutable unchanged = 0
        for i = 0 to shared - 1 do
            let oi = oldIslands.[i]
            let ni = newIslands.[i]
            if oi.Stamp = ni.Stamp && oi.Kind = ni.Kind then
                unchanged <- unchanged + 1
            else
                let bc = PhgOccurrenceBreadcrumb(parentScopeId, ni.Kind, i, ni.ByteStart, ni.ByteEnd, ni.Stamp)
                deltas.Add(PhgScopeDelta(PhgScopeChangeKind.Replace, i, i, oi.RootNode, ni.RootNode, bc))
        for i = shared to newIslands.Length - 1 do
            let ni = newIslands.[i]
            let bc = PhgOccurrenceBreadcrumb(parentScopeId, ni.Kind, i, ni.ByteStart, ni.ByteEnd, ni.Stamp)
            deltas.Add(PhgScopeDelta(PhgScopeChangeKind.Add, -1, i, -1, ni.RootNode, bc))
        for i = shared to oldIslands.Length - 1 do
            let oi = oldIslands.[i]
            let bc = PhgOccurrenceBreadcrumb(parentScopeId, oi.Kind, i, oi.ByteStart, oi.ByteEnd, oi.Stamp)
            deltas.Add(PhgScopeDelta(PhgScopeChangeKind.Retire, i, -1, oi.RootNode, -1, bc))
        PhgDeltaBatch(oldFp, newFp, false, unchanged, deltas.ToArray())
