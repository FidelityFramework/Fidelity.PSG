module Fidelity.PHG.PhgBinary

open System
open System.Buffers.Binary
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open Fidelity.PHG.PhgTypes

/// FPHGIDX1 zero-copy binary image codec aligned with Fidelity.PSG.Binary (FPSGIDX2):
///   64-byte header + 8-byte aligned contiguous Struct-of-Arrays sections.
///   Reads directly via MemoryMarshal.Cast with zero per-node deserialization!
let [<Literal>] HeaderBytes = 64
let [<Literal>] FormatVersion = 1u
let [<Literal>] SchemaVersion = 1u

// ASCII "FPHGIDX1" packed little-endian into a single uint64 for 1-instruction check
let [<Literal>] MagicU64 = 0x3158444947485046UL

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private align8 (n: int) : int = (n + 7) &&& ~~~7

/// Compute exact byte length of the FPHGIDX1 binary image for `g`.
let requiredBytes (g: PhgGraph) : int =
    let parentBytes = align8 (g.SyntaxNodeCount * 4)
    let scopeBytes  = align8 (g.SyntaxNodeCount * 4)
    let refBytes    = align8 (g.SyntaxNodeCount * 4)
    let edgeBytes   = g.EdgeCount * 16
    let srcBytes    = align8 (g.EdgeSourceCount * 4)
    HeaderBytes + parentBytes + scopeBytes + refBytes + edgeBytes + srcBytes

/// Encode a PhgGraph directly into a pre-allocated destination span. Returns bytes written.
let encodeInto (g: PhgGraph) (dest: Span<byte>) : int =
    let total = requiredBytes g
    if dest.Length < total then
        invalidArg (nameof dest) $"Destination span too small: need {total} bytes, got {dest.Length}"

    let n = g.SyntaxNodeCount
    let parentLen = n * 4
    let parentPad = align8 parentLen
    let edgeLen = g.EdgeCount * 16
    let srcLen = g.EdgeSourceCount * 4
    let srcPad = align8 srcLen

    let mutable off = HeaderBytes
    // Section 0: Parent[]
    if parentLen > 0 then
        MemoryMarshal.AsBytes(ReadOnlySpan<int>(g.Parent, 0, n)).CopyTo(dest.Slice(off, parentLen))
    if parentPad > parentLen then dest.Slice(off + parentLen, parentPad - parentLen).Clear()
    off <- off + parentPad

    // Section 1: ScopeOwner[]
    if parentLen > 0 then
        MemoryMarshal.AsBytes(ReadOnlySpan<int>(g.ScopeOwner, 0, n)).CopyTo(dest.Slice(off, parentLen))
    if parentPad > parentLen then dest.Slice(off + parentLen, parentPad - parentLen).Clear()
    off <- off + parentPad

    // Section 2: RefTarget[]
    if parentLen > 0 then
        MemoryMarshal.AsBytes(ReadOnlySpan<int>(g.RefTarget, 0, n)).CopyTo(dest.Slice(off, parentLen))
    if parentPad > parentLen then dest.Slice(off + parentLen, parentPad - parentLen).Clear()
    off <- off + parentPad

    // Section 3: Edges[] (16 bytes each, already 8-byte aligned)
    if edgeLen > 0 then
        MemoryMarshal.AsBytes(ReadOnlySpan<PhgEdge>(g.Edges, 0, g.EdgeCount)).CopyTo(dest.Slice(off, edgeLen))
    off <- off + edgeLen

    // Section 4: EdgeSources[]
    if srcLen > 0 then
        MemoryMarshal.AsBytes(ReadOnlySpan<int>(g.EdgeSources, 0, g.EdgeSourceCount)).CopyTo(dest.Slice(off, srcLen))
    if srcPad > srcLen then dest.Slice(off + srcLen, srcPad - srcLen).Clear()
    off <- off + srcPad

    // Checksum over payload [HeaderBytes .. total)
    let checksum = hashBytes64 (Span<byte>.op_Implicit(dest.Slice(HeaderBytes, total - HeaderBytes)))

    // Write 64-byte FPHGIDX1 header
    BinaryPrimitives.WriteUInt64LittleEndian(dest.Slice(0, 8), MagicU64)
    BinaryPrimitives.WriteUInt32LittleEndian(dest.Slice(8, 4), FormatVersion)
    BinaryPrimitives.WriteUInt32LittleEndian(dest.Slice(12, 4), SchemaVersion)
    BinaryPrimitives.WriteUInt64LittleEndian(dest.Slice(16, 8), g.SourceFingerprint)
    BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(24, 4), g.SyntaxNodeCount)
    BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(28, 4), g.Root)
    BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(32, 4), g.EdgeCount)
    BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(36, 4), g.StructuralEdgeCount)
    BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(40, 4), g.ReferenceEdgeCount)
    BinaryPrimitives.WriteInt32LittleEndian(dest.Slice(44, 4), g.EdgeSourceCount)
    BinaryPrimitives.WriteInt64LittleEndian(dest.Slice(48, 8), int64 total)
    BinaryPrimitives.WriteUInt64LittleEndian(dest.Slice(56, 8), checksum)
    total

/// Encode a PhgGraph into a newly allocated byte[].
let encode (g: PhgGraph) : byte[] =
    let buf = GC.AllocateUninitializedArray<byte>(requiredBytes g)
    encodeInto g (Span<byte>(buf)) |> ignore
    buf

/// Zero-copy ref-struct view over an FPHGIDX1 binary image (0 bytes allocated on open!).
[<IsByRefLike; Struct>]
type PhgBinaryView =
    val SyntaxNodeCount: int
    val Root: int
    val StructuralEdgeCount: int
    val ReferenceEdgeCount: int
    val SourceFingerprint: uint64
    val Parent: ReadOnlySpan<int>
    val ScopeOwner: ReadOnlySpan<int>
    val RefTarget: ReadOnlySpan<int>
    val Edges: ReadOnlySpan<PhgEdge>
    val EdgeSources: ReadOnlySpan<int>
    new(syntaxNodeCount, root, structuralEdgeCount, referenceEdgeCount, sourceFingerprint, parent, scopeOwner, refTarget, edges, edgeSources) =
        { SyntaxNodeCount = syntaxNodeCount
          Root = root
          StructuralEdgeCount = structuralEdgeCount
          ReferenceEdgeCount = referenceEdgeCount
          SourceFingerprint = sourceFingerprint
          Parent = parent
          ScopeOwner = scopeOwner
          RefTarget = refTarget
          Edges = edges
          EdgeSources = edgeSources }

/// Validate header + payload checksum and return a zero-copy span view over `data`.
let openZeroCopy (data: ReadOnlySpan<byte>) (verifyChecksum: bool) (view: outref<PhgBinaryView>) : Result<unit, string> =
    if data.Length < HeaderBytes then
        Error $"FPHGIDX1 truncated header: {data.Length} < {HeaderBytes}"
    else
        let magic = BinaryPrimitives.ReadUInt64LittleEndian(data.Slice(0, 8))
        let fmt = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(8, 4))
        let schema = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(12, 4))
        let fp = BinaryPrimitives.ReadUInt64LittleEndian(data.Slice(16, 8))
        let n = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(24, 4))
        let root = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(28, 4))
        let edgeCount = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(32, 4))
        let structCount = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(36, 4))
        let refCount = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(40, 4))
        let srcCount = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(44, 4))
        let totalBytes = BinaryPrimitives.ReadInt64LittleEndian(data.Slice(48, 8))
        let storedChecksum = BinaryPrimitives.ReadUInt64LittleEndian(data.Slice(56, 8))

        if magic <> MagicU64 then
            Error "Invalid FPHGIDX1 magic"
        elif fmt <> FormatVersion || schema <> SchemaVersion then
            Error $"Unsupported FPHGIDX1 version {fmt}.{schema}"
        elif n < 0 || edgeCount < 0 || srcCount < 0 then
            Error "Negative section count in FPHGIDX1 header"
        else
            let parentLen = n * 4
            let parentPad = align8 parentLen
            let edgeLen = edgeCount * 16
            let srcLen = srcCount * 4
            let srcPad = align8 srcLen
            let expectedTotal = int64 (HeaderBytes + parentPad * 3 + edgeLen + srcPad)
            if totalBytes <> expectedTotal || int64 data.Length < expectedTotal then
                Error $"FPHGIDX1 length mismatch: header={totalBytes} expected={expectedTotal} actual={data.Length}"
            elif verifyChecksum && hashBytes64 (data.Slice(HeaderBytes, int expectedTotal - HeaderBytes)) <> storedChecksum then
                Error "FPHGIDX1 payload checksum mismatch"
            else
                let off0 = HeaderBytes
                let off1 = off0 + parentPad
                let off2 = off1 + parentPad
                let off3 = off2 + parentPad
                let off4 = off3 + edgeLen
                let parentSpan = MemoryMarshal.Cast<byte, int>(data.Slice(off0, parentLen))
                let scopeSpan = MemoryMarshal.Cast<byte, int>(data.Slice(off1, parentLen))
                let refSpan = MemoryMarshal.Cast<byte, int>(data.Slice(off2, parentLen))
                let edgeSpan = MemoryMarshal.Cast<byte, PhgEdge>(data.Slice(off3, edgeLen))
                let srcSpan = MemoryMarshal.Cast<byte, int>(data.Slice(off4, srcLen))
                view <- PhgBinaryView(n, root, structCount, refCount, fp, parentSpan, scopeSpan, refSpan, edgeSpan, srcSpan)
                Ok ()

/// Decode an FPHGIDX1 binary image into an owned PhgGraph (fast bulk memcpy per section).
let decode (data: ReadOnlySpan<byte>) : Result<PhgGraph, string> =
    let mutable view = PhgBinaryView()
    match openZeroCopy data true &view with
    | Error e -> Error e
    | Ok () ->
        let n = view.SyntaxNodeCount
        let parent = if n > 0 then view.Parent.ToArray() else Array.empty
        let scopeOwner = if n > 0 then view.ScopeOwner.ToArray() else Array.empty
        let refTarget = if n > 0 then view.RefTarget.ToArray() else Array.empty
        let edges = if view.Edges.Length > 0 then view.Edges.ToArray() else Array.empty
        let srcs = if view.EdgeSources.Length > 0 then view.EdgeSources.ToArray() else Array.empty
        Ok (PhgGraph(
            n,
            view.Root,
            parent,
            scopeOwner,
            refTarget,
            edges,
            edges.Length,
            view.StructuralEdgeCount,
            view.ReferenceEdgeCount,
            srcs,
            srcs.Length,
            view.SourceFingerprint
        ))
