module Fidelity.PHG.PhgPhysicalStores

open System
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open Fidelity.PHG.PhgTypes
open Fidelity.PHG.PhgTypeStore

// ============================================================================
// 1. Canonical 27-Module Intrinsic Tagging (2 bytes/node, zero string match!)
// ============================================================================

/// Structured Clef intrinsic module codes (aligned with Alex witness categories, zero legacy PSG types).
module PhgIntrinsicModule =
    let [<Literal>] None          = 0uy
    let [<Literal>] Sys           = 1uy
    let [<Literal>] NativeDefault = 2uy
    let [<Literal>] String        = 3uy
    let [<Literal>] Array         = 4uy
    let [<Literal>] Math          = 5uy
    let [<Literal>] Unchecked     = 6uy
    let [<Literal>] Operators     = 7uy
    let [<Literal>] Parse         = 8uy
    let [<Literal>] Format        = 9uy
    let [<Literal>] Convert       = 10uy
    let [<Literal>] Crypto        = 11uy
    let [<Literal>] Bits          = 12uy
    let [<Literal>] DateTime      = 13uy
    let [<Literal>] TimeSpan      = 14uy
    let [<Literal>] FnPtr         = 15uy
    let [<Literal>] Mmio          = 16uy
    let [<Literal>] BorrowedView  = 17uy
    let [<Literal>] Lazy          = 18uy
    let [<Literal>] Seq           = 19uy
    let [<Literal>] SeqEnumerator = 20uy
    let [<Literal>] Arena         = 21uy
    let [<Literal>] Platform      = 22uy
    let [<Literal>] Map           = 23uy
    let [<Literal>] Set           = 24uy
    let [<Literal>] List          = 25uy
    let [<Literal>] Option        = 26uy
    let [<Literal>] Result        = 27uy
    let [<Literal>] Region        = 28uy
    let [<Literal>] Ptr           = 29uy

/// Common intrinsic operation sub-codes packed into the high byte of `uint16` IntrinsicTag.
module PhgIntrinsicOp =
    let [<Literal>] Generic   = 0uy
    let [<Literal>] Add       = 1uy
    let [<Literal>] Sub       = 2uy
    let [<Literal>] Mul       = 3uy
    let [<Literal>] Div       = 4uy
    let [<Literal>] Rem       = 5uy
    let [<Literal>] Eq        = 6uy
    let [<Literal>] Neq       = 7uy
    let [<Literal>] Lt        = 8uy
    let [<Literal>] Le        = 9uy
    let [<Literal>] Gt        = 10uy
    let [<Literal>] Ge        = 11uy
    let [<Literal>] BitAnd    = 12uy
    let [<Literal>] BitOr     = 13uy
    let [<Literal>] BitXor    = 14uy
    let [<Literal>] Shl       = 15uy
    let [<Literal>] Shr       = 16uy
    let [<Literal>] LogAnd    = 17uy
    let [<Literal>] LogOr     = 18uy
    let [<Literal>] LogNot    = 19uy
    let [<Literal>] Neg       = 20uy
    let [<Literal>] Pipe      = 21uy
    let [<Literal>] Cons      = 22uy
    let [<Literal>] Append    = 23uy
    let [<Literal>] CastInt   = 24uy
    let [<Literal>] CastFloat = 25uy
    let [<Literal>] CastStr   = 26uy
    let [<Literal>] Write     = 27uy
    let [<Literal>] Alloc     = 28uy
    let [<Literal>] MapOp     = 29uy
    let [<Literal>] BindOp    = 30uy
    let [<Literal>] FoldOp    = 31uy
    let [<Literal>] LengthOp  = 32uy
    let [<Literal>] SizeOfOp  = 33uy

module PhgIntrinsicTag =
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline pack (modId: byte) (opId: byte) : uint16 =
        uint16 modId ||| (uint16 opId <<< 8)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline moduleOf (tag: uint16) : byte = byte (tag &&& 0xFFus)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline opOf (tag: uint16) : byte = byte (tag >>> 8)

// ============================================================================
// 2. Compact Numeric Width Meets & SRTP Witnesses
// ============================================================================

/// Numeric width/sign adaptation kind (1 byte).
module PhgMeetKind =
    let [<Literal>] None           = 0uy
    let [<Literal>] ExtendUnsigned = 1uy
    let [<Literal>] ExtendSigned   = 2uy
    let [<Literal>] Truncate       = 3uy
    let [<Literal>] ExtendFloat    = 4uy
    let [<Literal>] TruncateFloat  = 5uy

/// Flat 4-byte numeric meet coeffect stored per node (`PhgRevision.NumericMeet[]`).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgNumericMeet =
    val Kind: byte
    val FromBits: byte
    val ToBits: byte
    val Flags: byte // bit 0 = isSigned
    new(kind, fromBits, toBits, isSigned) =
        { Kind = kind; FromBits = fromBits; ToBits = toBits; Flags = if isSigned then 1uy else 0uy }
    static member Empty = PhgNumericMeet(0uy, 0uy, 0uy, false)

/// Flat 16-byte SRTP operator / static-member witness row.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgSrtpWitness =
    val SiteNodeId: int
    val ArgTypeId: int
    val TargetNodeId: int // -1 for built-in static operator witness
    val OpTag: uint16     // Packed PhgIntrinsicTag
    val WitnessKind: byte // 0=StaticOp, 1=ComparisonOp, 2=UserStaticMember, 3=PlatformBinding
    val Flags: byte
    new(siteNodeId, argTypeId, targetNodeId, opTag, witnessKind, flags) =
        { SiteNodeId = siteNodeId; ArgTypeId = argTypeId; TargetNodeId = targetNodeId
          OpTag = opTag; WitnessKind = witnessKind; Flags = flags }

// ============================================================================
// 3. Abelian-Group Measure Algebra Store (Verified by PhgInvariants.measure_group_abelian)
// ============================================================================

/// Hash-consed flat SoA abelian group of canonical sorted `(baseDimId, intExp)` vectors!
/// Dimension 0 is dimensionless `1`. Equal canonical products ALWAYS share the exact same `dimId`,
/// making measure unification an O(1) integer equality check (`d1 = d2`)!
[<Sealed>]
type PhgMeasureStore(?initialCap: int) =
    let initCap = max 64 (defaultArg initialCap 128)
    let bucketCount = 256
    let bucketMask = bucketCount - 1

    let mutable dimStart = GC.AllocateUninitializedArray<int> initCap
    let mutable dimLen = GC.AllocateUninitializedArray<int> initCap
    let mutable dimHash = GC.AllocateUninitializedArray<uint64> initCap
    let mutable dimPrev = GC.AllocateUninitializedArray<int> initCap
    let buckets = Array.create bucketCount -1
    let mutable dimCount = 1

    let mutable termBases = GC.AllocateUninitializedArray<int>(initCap * 2)
    let mutable termExps = GC.AllocateUninitializedArray<int>(initCap * 2)
    let mutable termCount = 0
    let mutable nextBaseId = 1

    // Reusable scratch for canonical merge-add (zero alloc!)
    let mutable tmpBases = GC.AllocateUninitializedArray<int> 64
    let mutable tmpExps = GC.AllocateUninitializedArray<int> 64

    let initUnit () =
        dimStart.[0] <- 0
        dimLen.[0] <- 0
        dimHash.[0] <- 14695981039346656037UL
        dimPrev.[0] <- -1
        dimCount <- 1
        termCount <- 0
        nextBaseId <- 1

    do initUnit ()

    member _.DimCount = dimCount
    member _.TermCount = termCount
    member _.NextBaseId = nextBaseId
    member _.DimStart = dimStart
    member _.DimLen = dimLen
    member _.TermBases = termBases
    member _.TermExps = termExps

    member _.Reset() =
        Array.Fill(buckets, -1)
        initUnit ()

    member private _.GrowDims(need: int) =
        let mutable cap = max need (dimStart.Length * 2)
        let ns = GC.AllocateUninitializedArray<int> cap
        let nl = GC.AllocateUninitializedArray<int> cap
        let nh = GC.AllocateUninitializedArray<uint64> cap
        let np = GC.AllocateUninitializedArray<int> cap
        Array.Copy(dimStart, 0, ns, 0, dimCount)
        Array.Copy(dimLen, 0, nl, 0, dimCount)
        Array.Copy(dimHash, 0, nh, 0, dimCount)
        Array.Copy(dimPrev, 0, np, 0, dimCount)
        dimStart <- ns; dimLen <- nl; dimHash <- nh; dimPrev <- np

    member private _.GrowTerms(need: int) =
        let mutable cap = max need (termBases.Length * 2)
        let nb = GC.AllocateUninitializedArray<int> cap
        let ne = GC.AllocateUninitializedArray<int> cap
        Array.Copy(termBases, 0, nb, 0, termCount)
        Array.Copy(termExps, 0, ne, 0, termCount)
        termBases <- nb; termExps <- ne

    member private _.EnsureTmp(need: int) =
        if tmpBases.Length < need then
            let cap = max need (tmpBases.Length * 2)
            tmpBases <- GC.AllocateUninitializedArray<int> cap
            tmpExps <- GC.AllocateUninitializedArray<int> cap

    member private this.InternCanonical(bases: int[], exps: int[], len: int) : int =
        if len = 0 then 0
        else
            let mutable h = 14695981039346656037UL
            for i = 0 to len - 1 do
                h <- (h ^^^ uint64 (uint32 bases.[i])) * 1099511628211UL
                h <- (h ^^^ uint64 (uint32 exps.[i])) * 1099511628211UL
            let bi = int h &&& bucketMask
            let mutable slot = buckets.[bi]
            let mutable found = -1
            while slot >= 0 && found < 0 do
                if dimHash.[slot] = h && dimLen.[slot] = len then
                    let s0 = dimStart.[slot]
                    let mutable eq = true
                    let mutable j = 0
                    while j < len && eq do
                        if termBases.[s0 + j] <> bases.[j] || termExps.[s0 + j] <> exps.[j] then eq <- false
                        j <- j + 1
                    if eq then found <- slot
                if found < 0 then slot <- dimPrev.[slot]
            if found >= 0 then found
            else
                let id = dimCount
                if id >= dimStart.Length then this.GrowDims(id + 1)
                let ts0 = termCount
                if ts0 + len > termBases.Length then this.GrowTerms(ts0 + len)
                Array.Copy(bases, 0, termBases, ts0, len)
                Array.Copy(exps, 0, termExps, ts0, len)
                termCount <- ts0 + len
                dimStart.[id] <- ts0
                dimLen.[id] <- len
                dimHash.[id] <- h
                dimPrev.[id] <- buckets.[bi]
                buckets.[bi] <- id
                dimCount <- id + 1
                id

    /// Allocate a fresh primitive base dimension (e.g. `[<Measure>] type m`) and return its canonical `dimId`.
    member this.AllocBaseDim() : int =
        let b = nextBaseId
        nextBaseId <- b + 1
        tmpBases.[0] <- b
        tmpExps.[0] <- 1
        this.InternCanonical(tmpBases, tmpExps, 1)

    /// Multiply (`sign = 1`) or divide (`sign = -1`) two canonical dimensions in O(|d1| + |d2|),
    /// cancelling zero exponents per `PhgInvariants.measure_group_abelian`. Returns `-1` on exponent overflow (`|e| > 16`).
    member this.Combine(d1: int, d2: int, sign2: int) : int =
        if d1 < 0 || d1 >= dimCount || d2 < 0 || d2 >= dimCount then 0
        elif d2 = 0 then d1
        elif d1 = 0 && sign2 = 1 then d2
        else
            let s1, n1 = dimStart.[d1], dimLen.[d1]
            let s2, n2 = dimStart.[d2], dimLen.[d2]
            this.EnsureTmp(n1 + n2)
            let mutable i = 0
            let mutable j = 0
            let mutable k = 0
            let mutable overflow = false
            while i < n1 && j < n2 && not overflow do
                let b1 = termBases.[s1 + i]
                let b2 = termBases.[s2 + j]
                if b1 < b2 then
                    tmpBases.[k] <- b1; tmpExps.[k] <- termExps.[s1 + i]
                    k <- k + 1; i <- i + 1
                elif b2 < b1 then
                    let e = termExps.[s2 + j] * sign2
                    if e < -16 || e > 16 then overflow <- true
                    else tmpBases.[k] <- b2; tmpExps.[k] <- e; k <- k + 1; j <- j + 1
                else
                    let sum = termExps.[s1 + i] + termExps.[s2 + j] * sign2
                    if sum < -16 || sum > 16 then overflow <- true
                    elif sum <> 0 then
                        tmpBases.[k] <- b1; tmpExps.[k] <- sum; k <- k + 1
                    i <- i + 1; j <- j + 1
            while i < n1 && not overflow do
                tmpBases.[k] <- termBases.[s1 + i]; tmpExps.[k] <- termExps.[s1 + i]
                k <- k + 1; i <- i + 1
            while j < n2 && not overflow do
                let e = termExps.[s2 + j] * sign2
                if e < -16 || e > 16 then overflow <- true
                else tmpBases.[k] <- termBases.[s2 + j]; tmpExps.[k] <- e; k <- k + 1; j <- j + 1
            if overflow then -1
            else this.InternCanonical(tmpBases, tmpExps, k)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.Mul(d1: int, d2: int) : int = this.Combine(d1, d2, 1)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.Div(d1: int, d2: int) : int = this.Combine(d1, d2, -1)

    /// Raise a canonical dimension to integer power `exp` (returns `-1` if resulting exponent exceeds `[-16..16]`).
    member this.Pow(d: int, exp: int) : int =
        if d <= 0 || d >= dimCount || exp = 0 then 0
        elif exp = 1 then d
        else
            let s, n = dimStart.[d], dimLen.[d]
            this.EnsureTmp(n)
            let mutable overflow = false
            for i = 0 to n - 1 do
                let e = termExps.[s + i] * exp
                if e < -16 || e > 16 then overflow <- true
                else
                    tmpBases.[i] <- termBases.[s + i]
                    tmpExps.[i] <- e
            if overflow then -1
            else this.InternCanonical(tmpBases, tmpExps, n)

    /// Square root of a canonical dimension: halves every exponent if all are even; returns `-1` if any exponent is odd.
    member this.TrySqrt(d: int) : int =
        if d <= 0 || d >= dimCount then 0
        else
            let s, n = dimStart.[d], dimLen.[d]
            this.EnsureTmp(n)
            let mutable ok = true
            for i = 0 to n - 1 do
                let e = termExps.[s + i]
                if (e &&& 1) <> 0 then ok <- false
                else
                    tmpBases.[i] <- termBases.[s + i]
                    tmpExps.[i] <- e / 2
            if not ok then -1
            else this.InternCanonical(tmpBases, tmpExps, n)

// ============================================================================
// 4. Deduplicated Static UTF-8 String Pool (0 .NET string alloc on hot path!)
// ============================================================================

/// Contiguous byte-buffer static string literal pool with O(1) UTF-8 deduplication.
[<Sealed>]
type PhgStringPool(?initialBytes: int, ?initialEntries: int) =
    let bucketCount = 1024
    let bucketMask = bucketCount - 1
    let mutable bytes = GC.AllocateUninitializedArray<byte>(max 256 (defaultArg initialBytes 2048))
    let mutable byteLen = 0
    let mutable entryHash = GC.AllocateUninitializedArray<uint64>(max 64 (defaultArg initialEntries 128))
    let mutable entryOffset = GC.AllocateUninitializedArray<int>(max 64 (defaultArg initialEntries 128))
    let mutable entryLen = GC.AllocateUninitializedArray<int>(max 64 (defaultArg initialEntries 128))
    let mutable entryPrev = GC.AllocateUninitializedArray<int>(max 64 (defaultArg initialEntries 128))
    let buckets = Array.create bucketCount -1
    let mutable count = 0

    member _.Bytes = bytes
    member _.ByteLength = byteLen
    member _.EntryCount = count
    member _.EntryOffset = entryOffset
    member _.EntryLen = entryLen

    member _.Reset() =
        while count > 0 do
            count <- count - 1
            let bi = int entryHash.[count] &&& bucketMask
            buckets.[bi] <- entryPrev.[count]
        byteLen <- 0

    member private _.GrowBytes(need: int) =
        let mutable cap = max need (bytes.Length * 2)
        let next = GC.AllocateUninitializedArray<byte> cap
        Buffer.BlockCopy(bytes, 0, next, 0, byteLen)
        bytes <- next

    member private _.GrowEntries(need: int) =
        let mutable cap = max need (entryHash.Length * 2)
        let nh = GC.AllocateUninitializedArray<uint64> cap
        let no = GC.AllocateUninitializedArray<int> cap
        let nl = GC.AllocateUninitializedArray<int> cap
        let np = GC.AllocateUninitializedArray<int> cap
        Array.Copy(entryHash, 0, nh, 0, count)
        Array.Copy(entryOffset, 0, no, 0, count)
        Array.Copy(entryLen, 0, nl, 0, count)
        Array.Copy(entryPrev, 0, np, 0, count)
        entryHash <- nh; entryOffset <- no; entryLen <- nl; entryPrev <- np

    /// Intern a UTF-8 byte slice (stripping surrounding quotes if present) and return its deduplicated `PoolId`.
    member this.Intern(span: ReadOnlySpan<byte>) : int =
        let h = hashBytes64 span
        let bi = int h &&& bucketMask
        let mutable slot = buckets.[bi]
        let mutable found = -1
        while slot >= 0 && found < 0 do
            if entryHash.[slot] = h && entryLen.[slot] = span.Length &&
               ReadOnlySpan<byte>(bytes, entryOffset.[slot], entryLen.[slot]).SequenceEqual(span) then
                found <- slot
            else
                slot <- entryPrev.[slot]
        if found >= 0 then found
        else
            let id = count
            if id >= entryHash.Length then this.GrowEntries(id + 1)
            let off = byteLen
            if off + span.Length > bytes.Length then this.GrowBytes(off + span.Length)
            if span.Length > 0 then span.CopyTo(Span<byte>(bytes, off, span.Length))
            byteLen <- off + span.Length
            entryHash.[id] <- h
            entryOffset.[id] <- off
            entryLen.[id] <- span.Length
            entryPrev.[id] <- buckets.[bi]
            buckets.[bi] <- id
            count <- id + 1
            id

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.GetSpan(poolId: int) : ReadOnlySpan<byte> =
        if poolId < 0 || poolId >= count then ReadOnlySpan<byte>.Empty
        else ReadOnlySpan<byte>(bytes, entryOffset.[poolId], entryLen.[poolId])

// ============================================================================
// 5. Flat SoA Physical Layout Store (Records, Unions, Tuples, Closure Envs)
// ============================================================================

/// Capture slot kind (1 byte) for flat closure environment layout.
module PhgCaptureSlotKind =
    let [<Literal>] Scalar     = 0uy
    let [<Literal>] Decomposed = 1uy // ptr + len (string/array)
    let [<Literal>] Address    = 2uy // mutable cell / heap ref
    let [<Literal>] InlineAgg  = 3uy // inline record/tuple/union bytes

/// Flat 16-byte capture slot descriptor inside a closure environment.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgCaptureSlot =
    val SourceNodeId: int
    val ByteOffset: int
    val ByteSize: int
    val KindAndMut: int // bits 0..7: PhgCaptureSlotKind, bit 8: isMutable, bits 16..31: align
    new(sourceNodeId: int, byteOffset: int, byteSize: int, slotKind: byte, isMutable: bool, alignBytes: int) =
        { SourceNodeId = sourceNodeId
          ByteOffset = byteOffset
          ByteSize = byteSize
          KindAndMut = int slotKind ||| (if isMutable then 256 else 0) ||| ((alignBytes &&& 0xFFFF) <<< 16) }
    member inline this.SlotKind : byte = byte (this.KindAndMut &&& 0xFF)
    member inline this.IsMutable : bool = (this.KindAndMut &&& 256) <> 0
    member inline this.AlignBytes : int = (this.KindAndMut >>> 16) &&& 0xFFFF

/// Flat 28-byte physical layout record for a Baker `ClosureEnv` enrichment node.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgClosureEnvLayout =
    val EnrichmentNodeId: int
    val LambdaNodeId: int
    val PrefixBytes: int
    val TotalBytes: int
    val AlignBytes: int
    val SlotStart: int
    val SlotCount: int
    new(enrichmentNodeId, lambdaNodeId, prefixBytes, totalBytes, alignBytes, slotStart, slotCount) =
        { EnrichmentNodeId = enrichmentNodeId; LambdaNodeId = lambdaNodeId
          PrefixBytes = prefixBytes; TotalBytes = totalBytes; AlignBytes = alignBytes
          SlotStart = slotStart; SlotCount = slotCount }

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline alignUp (offset: int) (align: int) : int =
    if align <= 1 then offset
    else (offset + align - 1) &&& ~~~(align - 1)

/// Target-parameterized flat SoA physical layout table indexed directly by `TypeId`.
/// Computes ABI sizes, alignments, record field offsets, union tag/payload offsets, and closure env slots!
[<Sealed>]
type PhgLayoutStore(?initialTypes: int) =
    let initT = max 128 (defaultArg initialTypes 256)
    let mutable regBytes = 8
    let mutable ptrBytes = 8
    let mutable typeCount = 0

    let mutable sizeBytes = GC.AllocateUninitializedArray<int> initT
    let mutable alignBytes = GC.AllocateUninitializedArray<int> initT
    let mutable fieldStart = GC.AllocateUninitializedArray<int> initT
    let mutable fieldCount = GC.AllocateUninitializedArray<int> initT
    let mutable tagBytes = GC.AllocateUninitializedArray<byte> initT
    let mutable payloadOffset = GC.AllocateUninitializedArray<int> initT

    let mutable fieldOffsets = GC.AllocateUninitializedArray<int>(initT * 2)
    let mutable fieldTypes = GC.AllocateUninitializedArray<int>(initT * 2)
    let mutable totalFields = 0

    let mutable closureLayouts = GC.AllocateUninitializedArray<PhgClosureEnvLayout> 64
    let mutable closureCount = 0
    let mutable captureSlots = GC.AllocateUninitializedArray<PhgCaptureSlot> 128
    let mutable captureSlotCount = 0

    member _.RegisterBytes = regBytes
    member _.PointerBytes = ptrBytes
    member _.TypeCount = typeCount
    member _.SizeBytes = sizeBytes
    member _.AlignBytes = alignBytes
    member _.FieldStart = fieldStart
    member _.FieldCount = fieldCount
    member _.TagBytes = tagBytes
    member _.PayloadOffset = payloadOffset
    member _.FieldOffsets = fieldOffsets
    member _.FieldTypes = fieldTypes
    member _.TotalFields = totalFields
    member _.ClosureLayouts = closureLayouts
    member _.ClosureCount = closureCount
    member _.CaptureSlots = captureSlots
    member _.CaptureSlotCount = captureSlotCount

    member _.Prepare(registerBits: int, pointerBits: int, typesCount: int) : Result<unit, string> =
        if registerBits <= 0 || registerBits % 8 <> 0 || pointerBits <= 0 || pointerBits % 8 <> 0 then
            Error $"Invalid platform widths: RegisterBits={registerBits}, PointerBits={pointerBits}"
        else
            regBytes <- registerBits / 8
            ptrBytes <- pointerBits / 8
            typeCount <- typesCount
            totalFields <- 0
            closureCount <- 0
            captureSlotCount <- 0
            if sizeBytes.Length < typesCount then
                let cap = max typesCount (sizeBytes.Length * 2)
                sizeBytes <- GC.AllocateUninitializedArray<int> cap
                alignBytes <- GC.AllocateUninitializedArray<int> cap
                fieldStart <- GC.AllocateUninitializedArray<int> cap
                fieldCount <- GC.AllocateUninitializedArray<int> cap
                tagBytes <- GC.AllocateUninitializedArray<byte> cap
                payloadOffset <- GC.AllocateUninitializedArray<int> cap
            Array.Fill(sizeBytes, -1, 0, typesCount)
            Array.Fill(alignBytes, 1, 0, typesCount)
            Array.Clear(fieldStart, 0, typesCount)
            Array.Clear(fieldCount, 0, typesCount)
            Array.Clear(tagBytes, 0, typesCount)
            Array.Clear(payloadOffset, 0, typesCount)
            Ok ()

    member private _.EnsureFieldCap(need: int) =
        if fieldOffsets.Length < need then
            let cap = max need (fieldOffsets.Length * 2)
            let no = GC.AllocateUninitializedArray<int> cap
            let nt = GC.AllocateUninitializedArray<int> cap
            Array.Copy(fieldOffsets, 0, no, 0, totalFields)
            Array.Copy(fieldTypes, 0, nt, 0, totalFields)
            fieldOffsets <- no; fieldTypes <- nt

    /// Compute and cache ABI `(sizeBytes, alignBytes)` for any TypeId in `ts` (bounded depth, zero alloc!).
    member this.ComputeTypeLayout(ts: PhgTypeStore, tyId: int, depth: int) : struct (int * int) =
        let r = ts.Find(tyId)
        if r < 0 || r >= typeCount || depth > 24 then struct (ptrBytes, ptrBytes)
        elif sizeBytes.[r] >= 0 then struct (sizeBytes.[r], alignBytes.[r])
        else
            let struct (sz, al) =
                match ts.Kinds.[r] with
                | PhgTypeKind.Unit | PhgTypeKind.Void | PhgTypeKind.ExprQuote -> struct (0, 1)
                | PhgTypeKind.Bool | PhgTypeKind.Int8 | PhgTypeKind.UInt8 -> struct (1, 1)
                | PhgTypeKind.Char | PhgTypeKind.Int16 | PhgTypeKind.UInt16 -> struct (2, 2)
                | PhgTypeKind.Int32 | PhgTypeKind.UInt32 | PhgTypeKind.Float32 -> struct (4, 4)
                | PhgTypeKind.Int64 | PhgTypeKind.UInt64 | PhgTypeKind.Float64 -> struct (8, 8)
                | PhgTypeKind.Decimal -> struct (16, 8)
                | PhgTypeKind.Int | PhgTypeKind.UInt -> struct (regBytes, regBytes)
                | PhgTypeKind.NativeInt | PhgTypeKind.UNativeInt
                | PhgTypeKind.ByRef | PhgTypeKind.NativePtr | PhgTypeKind.Fun
                | PhgTypeKind.CHandle | PhgTypeKind.FnPtr -> struct (ptrBytes, ptrBytes)
                | PhgTypeKind.String | PhgTypeKind.Array | PhgTypeKind.ByteArray | PhgTypeKind.List | PhgTypeKind.Seq
                | PhgTypeKind.ReadOnlyView ->
                    struct (ptrBytes * 2, ptrBytes) // Fat descriptor: (base_ptr, length)
                | PhgTypeKind.Measure ->
                    this.ComputeTypeLayout(ts, ts.Data0.[r], depth + 1)
                | PhgTypeKind.Option ->
                    let innerK = ts.KindOf(ts.Data0.[r])
                    if innerK = PhgTypeKind.CHandle || innerK = PhgTypeKind.FnPtr then
                        // Zero-overhead null-pointer niche (`ffi-boundary.md §2.3`): None = 0, Some = non-null word
                        tagBytes.[r] <- 0uy
                        payloadOffset.[r] <- 0
                        struct (ptrBytes, ptrBytes)
                    else
                        let struct (es, ea) = this.ComputeTypeLayout(ts, ts.Data0.[r], depth + 1)
                        let al = max 1 ea
                        let pOff = alignUp 1 al
                        tagBytes.[r] <- 1uy
                        payloadOffset.[r] <- pOff
                        struct (alignUp (pOff + es) al, al)
                | PhgTypeKind.Result ->
                    let struct (os, oa) = this.ComputeTypeLayout(ts, ts.Data0.[r], depth + 1)
                    let struct (es, ea) = this.ComputeTypeLayout(ts, ts.Data1.[r], depth + 1)
                    let al = max 1 (max oa ea)
                    let pOff = alignUp 1 al
                    tagBytes.[r] <- 1uy
                    payloadOffset.[r] <- pOff
                    struct (alignUp (pOff + max os es) al, al)
                | PhgTypeKind.Tuple ->
                    let s = ts.Data0.[r]
                    let n = ts.Data1.[r]
                    let fStart = totalFields
                    this.EnsureFieldCap(fStart + n)
                    totalFields <- fStart + n
                    let mutable off = 0
                    let mutable maxAl = 1
                    for i = 0 to n - 1 do
                        let ft = ts.Args.[s + i]
                        let struct (fs, fa) = this.ComputeTypeLayout(ts, ft, depth + 1)
                        let fa' = max 1 fa
                        off <- alignUp off fa'
                        fieldOffsets.[fStart + i] <- off
                        fieldTypes.[fStart + i] <- ft
                        off <- off + fs
                        if fa' > maxAl then maxAl <- fa'
                    fieldStart.[r] <- fStart
                    fieldCount.[r] <- n
                    struct (alignUp off maxAl, maxAl)
                | PhgTypeKind.Enum -> struct (4, 4)
                | _ -> struct (ptrBytes, ptrBytes)
            sizeBytes.[r] <- sz
            alignBytes.[r] <- al
            struct (sz, al)

    /// Record explicit ABI layout for a Record type from its field TypeIds.
    member this.SetRecordLayout(ts: PhgTypeStore, recordTyId: int, fieldTys: ReadOnlySpan<int>) =
        let r = ts.Find(recordTyId)
        if r >= 0 && r < typeCount then
            let n = fieldTys.Length
            let fStart = totalFields
            this.EnsureFieldCap(fStart + n)
            totalFields <- fStart + n
            let mutable off = 0
            let mutable maxAl = 1
            for i = 0 to n - 1 do
                let ft = fieldTys.[i]
                let struct (fs, fa) = this.ComputeTypeLayout(ts, ft, 0)
                let fa' = max 1 fa
                off <- alignUp off fa'
                fieldOffsets.[fStart + i] <- off
                fieldTypes.[fStart + i] <- ft
                off <- off + fs
                if fa' > maxAl then maxAl <- fa'
            fieldStart.[r] <- fStart
            fieldCount.[r] <- n
            sizeBytes.[r] <- alignUp off maxAl
            alignBytes.[r] <- maxAl

    /// Record explicit ABI layout for a Discriminated Union type from its case payload TypeIds (`-1` for nullary cases).
    member this.SetUnionLayout(ts: PhgTypeStore, unionTyId: int, casePayloadTys: ReadOnlySpan<int>) =
        let r = ts.Find(unionTyId)
        if r >= 0 && r < typeCount then
            let n = casePayloadTys.Length
            let tb = if n <= 255 then 1 else 4
            let mutable maxPaySz = 0
            let mutable maxPayAl = tb
            for i = 0 to n - 1 do
                let pt = casePayloadTys.[i]
                if pt >= 0 then
                    let struct (ps, pa) = this.ComputeTypeLayout(ts, pt, 0)
                    if ps > maxPaySz then maxPaySz <- ps
                    if pa > maxPayAl then maxPayAl <- pa
            let pOff = if maxPaySz > 0 then alignUp tb maxPayAl else tb
            tagBytes.[r] <- byte tb
            payloadOffset.[r] <- pOff
            sizeBytes.[r] <- alignUp (pOff + maxPaySz) maxPayAl
            alignBytes.[r] <- maxPayAl

    /// Append a flat physical `PhgClosureEnvLayout` + aligned `PhgCaptureSlot`s for a Baker `ClosureEnv` node.
    member this.AddClosureLayout(enrichNodeId: int, lambdaNodeId: int, ts: PhgTypeStore, capNodes: ReadOnlySpan<int>, capTypes: ReadOnlySpan<int>, capMut: ReadOnlySpan<byte>) : int =
        let n = capNodes.Length
        let sStart = captureSlotCount
        if sStart + n > captureSlots.Length then
            let cap = max (sStart + n) (captureSlots.Length * 2)
            let next = GC.AllocateUninitializedArray<PhgCaptureSlot> cap
            Array.Copy(captureSlots, 0, next, 0, captureSlotCount)
            captureSlots <- next
        let prefix = ptrBytes // RegularClosure prefix = 1 code-pointer word
        let mutable off = prefix
        let mutable maxAl = ptrBytes
        for i = 0 to n - 1 do
            let ct = capTypes.[i]
            let isMut = capMut.[i] <> 0uy
            let ck = ts.KindOf(ct)
            let struct (slotKind, sz, al) =
                if isMut then
                    struct (PhgCaptureSlotKind.Address, ptrBytes, ptrBytes)
                elif ck = PhgTypeKind.String || ck = PhgTypeKind.Array || ck = PhgTypeKind.ByteArray then
                    struct (PhgCaptureSlotKind.Decomposed, ptrBytes * 2, ptrBytes)
                elif isNumericKind ck || ck = PhgTypeKind.Bool || ck = PhgTypeKind.Char || ck = PhgTypeKind.Unit then
                    let struct (s, a) = this.ComputeTypeLayout(ts, ct, 0)
                    struct (PhgCaptureSlotKind.Scalar, max 1 s, max 1 a)
                else
                    let struct (s, a) = this.ComputeTypeLayout(ts, ct, 0)
                    struct (PhgCaptureSlotKind.InlineAgg, max ptrBytes s, max 1 a)
            off <- alignUp off al
            captureSlots.[sStart + i] <- PhgCaptureSlot(capNodes.[i], off, sz, slotKind, isMut, al)
            off <- off + sz
            if al > maxAl then maxAl <- al
        captureSlotCount <- sStart + n
        let total = alignUp off maxAl
        let id = closureCount
        if id >= closureLayouts.Length then
            let next = GC.AllocateUninitializedArray<PhgClosureEnvLayout>(closureLayouts.Length * 2)
            Array.Copy(closureLayouts, 0, next, 0, closureCount)
            closureLayouts <- next
        closureLayouts.[id] <- PhgClosureEnvLayout(enrichNodeId, lambdaNodeId, prefix, total, maxAl, sStart, n)
        closureCount <- id + 1
        id
