module Fidelity.PHG.PhgCsrGraph

open System
open System.Numerics
open System.Runtime.CompilerServices
open System.Runtime.Intrinsics
open Fidelity.PHG.PhgTypes

/// AVX2 Vector256<byte> lane-filtered scanners over flat `NodeKind[]` columns (32 nodes/instruction).
/// Formally verified equivalent to ascending scalar scans by `PhgInvariants.simd_lane_filter_exact`.
module SimdScan =
    /// Collect all ascending indices `i in [0 .. count)` where `kinds.[i] = target` into `outBuf`.
    /// Returns the number of matched indices written (zero heap allocations!).
    let collectKind (kinds: byte[]) (count: int) (target: byte) (outBuf: int[]) : int =
        let mutable written = 0
        let mutable i = 0
        if Vector256.IsHardwareAccelerated && count >= 32 then
            let vTarget = Vector256.Create(target)
            let span = ReadOnlySpan<byte>(kinds, 0, count)
            let limit = count - 32
            while i <= limit do
                let chunk = Vector256.Create<byte>(span.Slice(i, 32))
                let mutable mask = Vector256.Equals(chunk, vTarget).ExtractMostSignificantBits()
                while mask <> 0u do
                    let tz = BitOperations.TrailingZeroCount(mask)
                    outBuf.[written] <- i + tz
                    written <- written + 1
                    mask <- mask &&& (mask - 1u)
                i <- i + 32
        while i < count do
            if kinds.[i] = target then
                outBuf.[written] <- i
                written <- written + 1
            i <- i + 1
        written

    /// Collect all ascending indices `i in [0 .. count)` where `kinds.[i] = k1 || kinds.[i] = k2`.
    let collectKind2 (kinds: byte[]) (count: int) (k1: byte) (k2: byte) (outBuf: int[]) : int =
        let mutable written = 0
        let mutable i = 0
        if Vector256.IsHardwareAccelerated && count >= 32 then
            let v1 = Vector256.Create(k1)
            let v2 = Vector256.Create(k2)
            let span = ReadOnlySpan<byte>(kinds, 0, count)
            let limit = count - 32
            while i <= limit do
                let chunk = Vector256.Create<byte>(span.Slice(i, 32))
                let hit = Vector256.Equals(chunk, v1) ||| Vector256.Equals(chunk, v2)
                let mutable mask = hit.ExtractMostSignificantBits()
                while mask <> 0u do
                    let tz = BitOperations.TrailingZeroCount(mask)
                    outBuf.[written] <- i + tz
                    written <- written + 1
                    mask <- mask &&& (mask - 1u)
                i <- i + 32
        while i < count do
            let b = kinds.[i]
            if b = k1 || b = k2 then
                outBuf.[written] <- i
                written <- written + 1
            i <- i + 1
        written

    /// Collect all ascending indices `i in [0 .. count)` where `kinds.[i]` matches any of `k1..k4`.
    let collectKind4 (kinds: byte[]) (count: int) (k1: byte) (k2: byte) (k3: byte) (k4: byte) (outBuf: int[]) : int =
        let mutable written = 0
        let mutable i = 0
        if Vector256.IsHardwareAccelerated && count >= 32 then
            let v1 = Vector256.Create(k1)
            let v2 = Vector256.Create(k2)
            let v3 = Vector256.Create(k3)
            let v4 = Vector256.Create(k4)
            let span = ReadOnlySpan<byte>(kinds, 0, count)
            let limit = count - 32
            while i <= limit do
                let chunk = Vector256.Create<byte>(span.Slice(i, 32))
                let hit =
                    Vector256.Equals(chunk, v1) ||| Vector256.Equals(chunk, v2) |||
                    Vector256.Equals(chunk, v3) ||| Vector256.Equals(chunk, v4)
                let mutable mask = hit.ExtractMostSignificantBits()
                while mask <> 0u do
                    let tz = BitOperations.TrailingZeroCount(mask)
                    outBuf.[written] <- i + tz
                    written <- written + 1
                    mask <- mask &&& (mask - 1u)
                i <- i + 32
        while i < count do
            let b = kinds.[i]
            if b = k1 || b = k2 || b = k3 || b = k4 then
                outBuf.[written] <- i
                written <- written + 1
            i <- i + 1
        written

    /// Collect all ascending indices `i in [0 .. count)` where `kinds.[i]` matches any of `k1..k3`.
    let collectKind3 (kinds: byte[]) (count: int) (k1: byte) (k2: byte) (k3: byte) (outBuf: int[]) : int =
        let mutable written = 0
        let mutable i = 0
        if Vector256.IsHardwareAccelerated && count >= 32 then
            let v1 = Vector256.Create(k1)
            let v2 = Vector256.Create(k2)
            let v3 = Vector256.Create(k3)
            let span = ReadOnlySpan<byte>(kinds, 0, count)
            let limit = count - 32
            while i <= limit do
                let chunk = Vector256.Create<byte>(span.Slice(i, 32))
                let hit = Vector256.Equals(chunk, v1) ||| Vector256.Equals(chunk, v2) ||| Vector256.Equals(chunk, v3)
                let mutable mask = hit.ExtractMostSignificantBits()
                while mask <> 0u do
                    let tz = BitOperations.TrailingZeroCount(mask)
                    outBuf.[written] <- i + tz
                    written <- written + 1
                    mask <- mask &&& (mask - 1u)
                i <- i + 32
        while i < count do
            let b = kinds.[i]
            if b = k1 || b = k2 || b = k3 then
                outBuf.[written] <- i
                written <- written + 1
            i <- i + 1
        written

    /// Collect all ascending indices `i in [0 .. count)` where `loKind <= kinds.[i] <= hiKind`.
    let collectKindRange (kinds: byte[]) (count: int) (loKind: byte) (hiKind: byte) (outBuf: int[]) : int =
        let mutable written = 0
        let mutable i = 0
        let width = hiKind - loKind
        if Vector256.IsHardwareAccelerated && count >= 32 then
            let vLo = Vector256.Create(loKind)
            let vWidth = Vector256.Create(width)
            let span = ReadOnlySpan<byte>(kinds, 0, count)
            let limit = count - 32
            while i <= limit do
                let chunk = Vector256.Create<byte>(span.Slice(i, 32))
                let diff = Vector256.Subtract(chunk, vLo)
                let hit = Vector256.LessThanOrEqual(diff, vWidth)
                let mutable mask = hit.ExtractMostSignificantBits()
                while mask <> 0u do
                    let tz = BitOperations.TrailingZeroCount(mask)
                    outBuf.[written] <- i + tz
                    written <- written + 1
                    mask <- mask &&& (mask - 1u)
                i <- i + 32
        while i < count do
            let b = kinds.[i]
            if byte (b - loKind) <= width then
                outBuf.[written] <- i
                written <- written + 1
            i <- i + 1
        written

    /// Vectorized early-exit predicate: true iff any `kinds.[i]` matches `k1..k4` (32 nodes/instruction).
    let anyKind4 (kinds: byte[]) (count: int) (k1: byte) (k2: byte) (k3: byte) (k4: byte) : bool =
        let mutable i = 0
        let mutable found = false
        if Vector256.IsHardwareAccelerated && count >= 32 then
            let v1 = Vector256.Create(k1)
            let v2 = Vector256.Create(k2)
            let v3 = Vector256.Create(k3)
            let v4 = Vector256.Create(k4)
            let span = ReadOnlySpan<byte>(kinds, 0, count)
            let limit = count - 32
            while i <= limit && not found do
                let chunk = Vector256.Create<byte>(span.Slice(i, 32))
                let hit =
                    Vector256.Equals(chunk, v1) ||| Vector256.Equals(chunk, v2) |||
                    Vector256.Equals(chunk, v3) ||| Vector256.Equals(chunk, v4)
                if hit.ExtractMostSignificantBits() <> 0u then found <- true
                i <- i + 32
        while i < count && not found do
            let b = kinds.[i]
            if b = k1 || b = k2 || b = k3 || b = k4 then found <- true
            i <- i + 1
        found

    /// Vectorized early-exit predicate: true iff any `kinds.[i]` is in `[loKind .. hiKind]` or equals `k1` or `k2`.
    let anyKindRangeOr2 (kinds: byte[]) (count: int) (loKind: byte) (hiKind: byte) (k1: byte) (k2: byte) : bool =
        let mutable i = 0
        let mutable found = false
        let width = hiKind - loKind
        if Vector256.IsHardwareAccelerated && count >= 32 then
            let vLo = Vector256.Create(loKind)
            let vWidth = Vector256.Create(width)
            let v1 = Vector256.Create(k1)
            let v2 = Vector256.Create(k2)
            let span = ReadOnlySpan<byte>(kinds, 0, count)
            let limit = count - 32
            while i <= limit && not found do
                let chunk = Vector256.Create<byte>(span.Slice(i, 32))
                let hit =
                    Vector256.LessThanOrEqual(Vector256.Subtract(chunk, vLo), vWidth) |||
                    Vector256.Equals(chunk, v1) ||| Vector256.Equals(chunk, v2)
                if hit.ExtractMostSignificantBits() <> 0u then found <- true
                i <- i + 32
        while i < count && not found do
            let b = kinds.[i]
            if byte (b - loKind) <= width || b = k1 || b = k2 then found <- true
            i <- i + 1
        found

    /// Vectorized early-exit scan over `IntrinsicTag[]` (`uint16`, low byte = moduleId) for `modA` or `modB` (16 nodes/instruction).
    let anyIntrinsicMod2 (intr: uint16[]) (count: int) (modA: byte) (modB: byte) : bool =
        let mutable i = 0
        let mutable found = false
        let mA = uint16 modA
        let mB = uint16 modB
        if Vector256.IsHardwareAccelerated && count >= 16 then
            let vMask = Vector256.Create(0x00FFus)
            let vA = Vector256.Create(mA)
            let vB = Vector256.Create(mB)
            let span = ReadOnlySpan<uint16>(intr, 0, count)
            let limit = count - 16
            while i <= limit && not found do
                let chunk = Vector256.Create<uint16>(span.Slice(i, 16))
                let mods = chunk &&& vMask
                let hit = Vector256.Equals(mods, vA) ||| Vector256.Equals(mods, vB)
                if hit <> Vector256<uint16>.Zero then found <- true
                i <- i + 16
        while i < count && not found do
            let m = intr.[i] &&& 0xFFus
            if m = mA || m = mB then found <- true
            i <- i + 1
        found

    /// Vectorized scan over `IntrinsicTag[]` (`uint16`, low byte = moduleId) collecting indices where `(intr.[i] &&& 0xFFus)` equals `modA` or `modB`.
    let collectIntrinsicMod2 (intr: uint16[]) (count: int) (modA: byte) (modB: byte) (outBuf: int[]) : int =
        let mutable written = 0
        let mutable i = 0
        let mA = uint16 modA
        let mB = uint16 modB
        if Vector256.IsHardwareAccelerated && count >= 16 then
            let vMask = Vector256.Create(0x00FFus)
            let vA = Vector256.Create(mA)
            let vB = Vector256.Create(mB)
            let span = ReadOnlySpan<uint16>(intr, 0, count)
            let limit = count - 16
            while i <= limit do
                let chunk = Vector256.Create<uint16>(span.Slice(i, 16))
                let mods = chunk &&& vMask
                let hit = Vector256.Equals(mods, vA) ||| Vector256.Equals(mods, vB)
                if hit <> Vector256<uint16>.Zero then
                    let mutable mask = hit.AsByte().ExtractMostSignificantBits()
                    // Each uint16 lane occupies 2 consecutive bits (even bit = low byte, odd bit = high byte) -> step by bit >> 1!
                    while mask <> 0u do
                        let tz = BitOperations.TrailingZeroCount(mask)
                        outBuf.[written] <- i + (tz >>> 1)
                        written <- written + 1
                        mask <- mask &&& ~~~(3u <<< (tz &&& ~~~1))
                i <- i + 16
        while i < count do
            let m = intr.[i] &&& 0xFFus
            if m = mA || m = mB then
                outBuf.[written] <- i
                written <- written + 1
            i <- i + 1
        written

    /// Vectorized scan over `IntrinsicTag[]` (`uint16`) for any non-zero tag (`intr.[i] <> 0us`).
    let collectNonZeroIntrinsics (intr: uint16[]) (count: int) (outBuf: int[]) : int =
        let mutable written = 0
        let mutable i = 0
        if Vector256.IsHardwareAccelerated && count >= 16 then
            let vZero = Vector256<uint16>.Zero
            let span = ReadOnlySpan<uint16>(intr, 0, count)
            let limit = count - 16
            while i <= limit do
                let chunk = Vector256.Create<uint16>(span.Slice(i, 16))
                let eqZero = Vector256.Equals(chunk, vZero)
                let mutable mask = ~~~(eqZero.AsByte().ExtractMostSignificantBits())
                while mask <> 0u do
                    let tz = BitOperations.TrailingZeroCount(mask)
                    outBuf.[written] <- i + (tz >>> 1)
                    written <- written + 1
                    mask <- mask &&& ~~~(3u <<< (tz &&& ~~~1))
                i <- i + 16
        while i < count do
            if intr.[i] <> 0us then
                outBuf.[written] <- i
                written <- written + 1
            i <- i + 1
        written

/// AVX2 Vector256<uint64> bit-parallel operations over 1-bit-per-node dense bitsets (256 nodes/instruction).
module BitsetSimd =
    /// Vectorized `dst |= src` over `wordCount` 64-bit words. Returns `true` if any bit newly flipped 0 -> 1.
    let orInto (dst: uint64[]) (src: uint64[]) (wordCount: int) : bool =
        let mutable changed = false
        let mutable i = 0
        if Vector256.IsHardwareAccelerated && wordCount >= 4 then
            let limit = wordCount - 4
            while i <= limit do
                let d = Vector256.LoadUnsafe(&dst.[i])
                let s = Vector256.LoadUnsafe(&src.[i])
                let u = d ||| s
                if u <> d then
                    Vector256.StoreUnsafe(u, &dst.[i])
                    changed <- true
                i <- i + 4
        while i < wordCount do
            let d = dst.[i]
            let u = d ||| src.[i]
            if u <> d then
                dst.[i] <- u
                changed <- true
            i <- i + 1
        changed

    /// Vectorized `dst &= ~src` over `wordCount` 64-bit words.
    let andNotInto (dst: uint64[]) (src: uint64[]) (wordCount: int) =
        let mutable i = 0
        if Vector256.IsHardwareAccelerated && wordCount >= 4 then
            let limit = wordCount - 4
            while i <= limit do
                let d = Vector256.LoadUnsafe(&dst.[i])
                let s = Vector256.LoadUnsafe(&src.[i])
                Vector256.StoreUnsafe(Vector256.AndNot(d, s), &dst.[i])
                i <- i + 4
        while i < wordCount do
            dst.[i] <- dst.[i] &&& (~~~src.[i])
            i <- i + 1

    /// Fast hardware popcount over `nodeCount` bits (masks trailing unused bits in final word).
    let popCount (bits: uint64[]) (nodeCount: int) : int =
        if nodeCount <= 0 then 0
        else
            let fullWords = nodeCount >>> 6
            let rem = nodeCount &&& 63
            let mutable total = 0
            for i = 0 to fullWords - 1 do
                total <- total + BitOperations.PopCount(bits.[i])
            if rem > 0 then
                let mask = (1UL <<< rem) - 1UL
                total <- total + BitOperations.PopCount(bits.[fullWords] &&& mask)
            total

/// Compact Compressed Sparse Row (CSR) hyperedge adjacency index (`Target -> incoming SrcStart[]`).
/// Zero `Map`, zero `ResizeArray`, O(1) slice access for children, incoming references, and captures!
[<Struct>]
type PhgCsrIndex =
    val NodeCount: int
    val EdgeCount: int
    val RowOffsets: int[]     // Length >= NodeCount + 1; edges for node `u` live at [RowOffsets[u] .. RowOffsets[u+1])
    val ColSources: int[]     // Length >= EdgeCount; source NodeId for each incident edge
    val ColClasses: byte[]    // Length >= EdgeCount; PhgEdgeClass
    val ColRoles: byte[]      // Length >= EdgeCount; PhgEdgeRole
    new(nodeCount, edgeCount, rowOffsets, colSources, colClasses, colRoles) =
        { NodeCount = nodeCount
          EdgeCount = edgeCount
          RowOffsets = rowOffsets
          ColSources = colSources
          ColClasses = colClasses
          ColRoles = colRoles }

    static member Empty =
        PhgCsrIndex(0, 0, Array.empty, Array.empty, Array.empty, Array.empty)

/// Reusable pooled workspace for building `PhgCsrIndex` in 2 cache-linear O(N + E) passes (0 B alloc!).
[<Sealed>]
type PhgCsrWorkspace(?initialNodes: int) =
    let initN = max 256 (defaultArg initialNodes 1024)
    let initE = initN + (initN >>> 2)
    let mutable rowOffsets = GC.AllocateUninitializedArray<int>(initN + 1)
    let mutable writeCursor = GC.AllocateUninitializedArray<int> initN
    let mutable colSources = GC.AllocateUninitializedArray<int> initE
    let mutable colClasses = GC.AllocateUninitializedArray<byte> initE
    let mutable colRoles = GC.AllocateUninitializedArray<byte> initE

    member private _.EnsureCapacity(nodeCount: int, edgeCount: int) =
        if rowOffsets.Length < nodeCount + 1 then
            let mutable cap = max (nodeCount + 1) (rowOffsets.Length * 2)
            rowOffsets <- GC.AllocateUninitializedArray<int> cap
            writeCursor <- GC.AllocateUninitializedArray<int> cap
        if colSources.Length < edgeCount then
            let mutable cap = max edgeCount (colSources.Length * 2)
            colSources <- GC.AllocateUninitializedArray<int> cap
            colClasses <- GC.AllocateUninitializedArray<byte> cap
            colRoles <- GC.AllocateUninitializedArray<byte> cap

    /// Build a CSR index over `edges.[0 .. edgeCount - 1]` grouped by `e.Target` in O(N + E).
    member this.Build(nodeCount: int, edges: PhgEdge[], edgeCount: int) : PhgCsrIndex =
        if nodeCount <= 0 then
            PhgCsrIndex.Empty
        else
            this.EnsureCapacity(nodeCount, edgeCount)
            Array.Clear(rowOffsets, 0, nodeCount + 1)

            // Pass 1: count degree per Target
            for i = 0 to edgeCount - 1 do
                let e = edges.[i]
                if e.SrcCount = 1 && e.Target >= 0 && e.Target < nodeCount then
                    rowOffsets.[e.Target + 1] <- rowOffsets.[e.Target + 1] + 1

            // Prefix sum into RowOffsets & seed WriteCursor
            let mutable acc = 0
            for u = 0 to nodeCount - 1 do
                acc <- acc + rowOffsets.[u]
                rowOffsets.[u] <- acc
                writeCursor.[u] <- acc
            acc <- acc + rowOffsets.[nodeCount]
            rowOffsets.[nodeCount] <- acc

            // Pass 2: scatter edges into contiguous CSR rows
            for i = 0 to edgeCount - 1 do
                let e = edges.[i]
                if e.SrcCount = 1 && e.Target >= 0 && e.Target < nodeCount then
                    let dst = writeCursor.[e.Target]
                    writeCursor.[e.Target] <- dst + 1
                    colSources.[dst] <- e.SrcStart
                    colClasses.[dst] <- e.EdgeClass
                    colRoles.[dst] <- e.Role

            PhgCsrIndex(nodeCount, acc, rowOffsets, colSources, colClasses, colRoles)
