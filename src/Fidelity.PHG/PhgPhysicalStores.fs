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
    let [<Literal>] View          = 30uy
    let [<Literal>] Clifford      = 31uy
    let [<Literal>] Atomic        = 32uy
    let [<Literal>] Reactive      = 33uy
    let [<Literal>] Js            = 34uy
    let [<Literal>] Mbs           = 35uy
    let [<Literal>] Nss           = 36uy
    let [<Literal>] CredAuth      = 37uy
    let [<Literal>] Gpu           = 38uy
    let [<Literal>] Hw            = 39uy
    let [<Literal>] Observable    = 40uy
    let [<Literal>] Subscription  = 41uy
    let [<Literal>] Actor         = 42uy
    let [<Literal>] Ariel         = 43uy
    let [<Literal>] Neg           = 44uy
    let [<Literal>] Frac          = 45uy
    let [<Literal>] Contract      = 46uy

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
    let mutable baseTorsion = Array.zeroCreate<int> 64 // 0 = free Z generator; m > 1 = Z_m torsion (e.g. parity: m = 2)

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
        Array.Clear(baseTorsion, 0, baseTorsion.Length)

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

    member private _.EnsureTorsionCap(b: int) =
        if b >= baseTorsion.Length then
            let mutable cap = max (b + 1) (baseTorsion.Length * 2)
            let next = Array.zeroCreate<int> cap
            Array.Copy(baseTorsion, 0, next, 0, baseTorsion.Length)
            baseTorsion <- next

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member private _.NormalizeExp(b: int, e: int) : int =
        let m = if b >= 0 && b < baseTorsion.Length then baseTorsion.[b] else 0
        if m > 1 then
            let r = e % m
            if r < 0 then r + m else r
        else e

    /// Allocate a fresh primitive base dimension (e.g. `[<Measure>] type m`) and return its canonical `dimId`.
    member this.AllocBaseDim() : int =
        let b = nextBaseId
        nextBaseId <- b + 1
        this.EnsureTorsionCap(b)
        baseTorsion.[b] <- 0
        tmpBases.[0] <- b
        tmpExps.[0] <- 1
        this.InternCanonical(tmpBases, tmpExps, 1)

    /// Allocate a torsion base dimension (`modulus = 2` for `parity`, `parity * parity ≡ 1`, `spec/grade-discipline.md` §2.2).
    member this.AllocTorsionBaseDim(modulus: int) : int =
        let b = nextBaseId
        nextBaseId <- b + 1
        this.EnsureTorsionCap(b)
        baseTorsion.[b] <- if modulus > 1 then modulus else 0
        tmpBases.[0] <- b
        tmpExps.[0] <- 1
        this.InternCanonical(tmpBases, tmpExps, 1)

    /// Multiply (`sign = 1`) or divide (`sign = -1`) two canonical dimensions in O(|d1| + |d2|),
    /// cancelling zero exponents per `PhgInvariants.measure_group_abelian` and reducing torsion exponents mod m.
    /// Returns `-1` on exponent overflow (`|e| > 16`).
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
                    let e = this.NormalizeExp(b1, termExps.[s1 + i])
                    if e <> 0 then tmpBases.[k] <- b1; tmpExps.[k] <- e; k <- k + 1
                    i <- i + 1
                elif b2 < b1 then
                    let e = this.NormalizeExp(b2, termExps.[s2 + j] * sign2)
                    if e < -16 || e > 16 then overflow <- true
                    elif e <> 0 then tmpBases.[k] <- b2; tmpExps.[k] <- e; k <- k + 1
                    j <- j + 1
                else
                    let sum = this.NormalizeExp(b1, termExps.[s1 + i] + termExps.[s2 + j] * sign2)
                    if sum < -16 || sum > 16 then overflow <- true
                    elif sum <> 0 then
                        tmpBases.[k] <- b1; tmpExps.[k] <- sum; k <- k + 1
                    i <- i + 1; j <- j + 1
            while i < n1 && not overflow do
                let b1 = termBases.[s1 + i]
                let e = this.NormalizeExp(b1, termExps.[s1 + i])
                if e <> 0 then tmpBases.[k] <- b1; tmpExps.[k] <- e; k <- k + 1
                i <- i + 1
            while j < n2 && not overflow do
                let b2 = termBases.[s2 + j]
                let e = this.NormalizeExp(b2, termExps.[s2 + j] * sign2)
                if e < -16 || e > 16 then overflow <- true
                elif e <> 0 then tmpBases.[k] <- b2; tmpExps.[k] <- e; k <- k + 1
                j <- j + 1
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
            let mutable k = 0
            for i = 0 to n - 1 do
                let b = termBases.[s + i]
                let e = this.NormalizeExp(b, termExps.[s + i] * exp)
                if e < -16 || e > 16 then overflow <- true
                elif e <> 0 then
                    tmpBases.[k] <- b
                    tmpExps.[k] <- e
                    k <- k + 1
            if overflow then -1
            else this.InternCanonical(tmpBases, tmpExps, k)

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
                | PhgTypeKind.CHandle | PhgTypeKind.FnPtr
                | PhgTypeKind.Incremental | PhgTypeKind.Signal | PhgTypeKind.Effect | PhgTypeKind.Store | PhgTypeKind.Owner ->
                    struct (ptrBytes, ptrBytes)
                | PhgTypeKind.String | PhgTypeKind.Array | PhgTypeKind.ByteArray | PhgTypeKind.List | PhgTypeKind.Seq
                | PhgTypeKind.ReadOnlyView | PhgTypeKind.View | PhgTypeKind.Multivector ->
                    struct (ptrBytes * 2, ptrBytes) // Fat descriptor: (base_ptr, length)
                | PhgTypeKind.Arena ->
                    struct (ptrBytes * 3, ptrBytes) // NTUCompound(3) = { Base, Capacity, Position } (`memory-regions.md`)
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

// ============================================================================
// 6. Geometric Algebra Grade & Blade-Support Coeffect Store (`spec/grade-discipline.md`)
//    Zero cost when `AlgebraCount = 0` (§7.1 Optionality)!
// ============================================================================

/// Declared Clifford algebra `Cl(p, q, r)` (`spec/grade-discipline.md` §3, §7.8).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgAlgebraDesc =
    val Id: int
    val P: byte
    val Q: byte
    val R: byte
    val Dim: byte
    val DeclNodeG: int
    val ParityDimId: int
    val Name: string
    new(id, p, q, r, declNodeG, parityDimId, name) =
        { Id = id; P = p; Q = q; R = r; Dim = p + q + r; DeclNodeG = declNodeG; ParityDimId = parityDimId; Name = name }
    member inline this.BladeCount : int = 1 <<< int this.Dim
    member inline this.NegMask : int =
        let mutable m = 0
        for i = int this.P to int this.P + int this.Q - 1 do m <- m ||| (1 <<< i)
        m
    member inline this.DegenMask : int =
        let mutable m = 0
        for i = int this.P + int this.Q to int this.Dim - 1 do m <- m ||| (1 <<< i)
        m

/// Blade support bitvector & Cayley sign helpers matching `ClefSpec.Semantics.GradeDiscipline` bit-for-bit!
module PhgGradeMath =
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline popcount32 (x: uint32) : int = System.Numerics.BitOperations.PopCount(x)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let inline popcount64 (x: uint64) : int = System.Numerics.BitOperations.PopCount(x)

    /// Exact Cayley sign in {-1, 0, +1} for basis product `e_a * e_b` in `alg`.
    let cayleySign (alg: inref<PhgAlgebraDesc>) (a: int) (b: int) : int =
        let common = a &&& b
        if (common &&& alg.DegenMask) <> 0 then 0
        else
            let mutable swaps = 0
            let mutable aShift = a >>> 1
            while aShift <> 0 do
                swaps <- swaps + popcount32 (uint32 (aShift &&& b))
                aShift <- aShift >>> 1
            let negSq = popcount32 (uint32 (common &&& alg.NegMask))
            if ((swaps + negSq) &&& 1) = 0 then 1 else -1

    let supGp (alg: inref<PhgAlgebraDesc>) (ba: uint64) (bb: uint64) : uint64 =
        let lim = alg.BladeCount
        let mutable res = 0UL
        for a = 0 to lim - 1 do
            if ((ba >>> a) &&& 1UL) <> 0UL then
                for b = 0 to lim - 1 do
                    if ((bb >>> b) &&& 1UL) <> 0UL && cayleySign &alg a b <> 0 then
                        res <- res ||| (1UL <<< (a ^^^ b))
        res

    let supOuter (alg: inref<PhgAlgebraDesc>) (ba: uint64) (bb: uint64) : uint64 =
        let lim = alg.BladeCount
        let mutable res = 0UL
        for a = 0 to lim - 1 do
            if ((ba >>> a) &&& 1UL) <> 0UL then
                for b = 0 to lim - 1 do
                    if ((bb >>> b) &&& 1UL) <> 0UL && (a &&& b) = 0 then
                        res <- res ||| (1UL <<< (a ^^^ b))
        res

    let supInner (alg: inref<PhgAlgebraDesc>) (ba: uint64) (bb: uint64) : uint64 =
        let lim = alg.BladeCount
        let mutable res = 0UL
        for a = 0 to lim - 1 do
            if ((ba >>> a) &&& 1UL) <> 0UL then
                for b = 0 to lim - 1 do
                    if ((bb >>> b) &&& 1UL) <> 0UL then
                        let c = a &&& b
                        if (c = a || c = b) && cayleySign &alg a b <> 0 then
                            res <- res ||| (1UL <<< (a ^^^ b))
        res

    let supGradeProj (alg: inref<PhgAlgebraDesc>) (k: int) (beta: uint64) : uint64 =
        let lim = alg.BladeCount
        let mutable res = 0UL
        for a = 0 to lim - 1 do
            if ((beta >>> a) &&& 1UL) <> 0UL && popcount32 (uint32 a) = k then
                res <- res ||| (1UL <<< a)
        res

    let supComplement (alg: inref<PhgAlgebraDesc>) (beta: uint64) : uint64 =
        let lim = alg.BladeCount
        let full = lim - 1
        let mutable res = 0UL
        for a = 0 to lim - 1 do
            if ((beta >>> a) &&& 1UL) <> 0UL then
                res <- res ||| (1UL <<< (full ^^^ a))
        res

    let supRegressive (alg: inref<PhgAlgebraDesc>) (ba: uint64) (bb: uint64) : uint64 =
        supComplement &alg (supOuter &alg (supComplement &alg ba) (supComplement &alg bb))

    /// Narrow support `beta` to blades whose grade parity matches `isOdd` (`spec/grade-discipline.md` §4).
    let narrowByParity (alg: inref<PhgAlgebraDesc>) (isOdd: bool) (beta: uint64) : uint64 =
        let lim = alg.BladeCount
        let target = if isOdd then 1 else 0
        let mutable res = 0UL
        for a = 0 to lim - 1 do
            if ((beta >>> a) &&& 1UL) <> 0UL && (popcount32 (uint32 a) &&& 1) = target then
                res <- res ||| (1UL <<< a)
        res

    /// Popcount image grade view `sigma(beta)` (`spec/grade-discipline.md` §3.5).
    let gradeView (alg: inref<PhgAlgebraDesc>) (beta: uint64) : uint64 =
        let lim = alg.BladeCount
        let mutable res = 0UL
        for a = 0 to lim - 1 do
            if ((beta >>> a) &&& 1UL) <> 0UL then
                res <- res ||| (1UL <<< popcount32 (uint32 a))
        res

    /// Compact slot index `[0..|beta|-1]` for basis blade `blade` inside packed support `beta` (`-1` if absent).
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    let packedSlotOf (beta: uint64) (blade: int) : int =
        if blade < 0 || blade >= 64 || ((beta >>> blade) &&& 1UL) = 0UL then -1
        else
            let lowerMask = (1UL <<< blade) - 1UL
            popcount64 (beta &&& lowerMask)

/// Pooled flat SoA blade-support & algebra coeffect store (`O(1)` reset, zero allocation when unused!).
[<Sealed>]
type PhgGradeStore() =
    let mutable algebras = Array.zeroCreate<PhgAlgebraDesc> 8
    let mutable algebraCount = 0
    let mutable nodeSupport = Array.empty<uint64>
    let mutable nodeAlgId = Array.empty<int16>
    let mutable nodeParity = Array.empty<byte> // 0 = unknown, 1 = even, 2 = odd
    let mutable nodeHasSupport = Array.empty<byte>
    let mutable nodeCount = 0

    member _.Algebras = algebras
    member _.AlgebraCount = algebraCount
    member _.NodeSupport = nodeSupport
    member _.NodeAlgId = nodeAlgId
    member _.NodeParity = nodeParity
    member _.NodeHasSupport = nodeHasSupport
    member _.NodeCount = nodeCount

    member _.Reset() =
        algebraCount <- 0
        nodeCount <- 0

    member _.AddAlgebra(p: byte, q: byte, r: byte, declNodeG: int, parityDimId: int, name: string) : int =
        let id = algebraCount
        if id >= algebras.Length then
            let next = Array.zeroCreate<PhgAlgebraDesc>(algebras.Length * 2)
            Array.Copy(algebras, 0, next, 0, algebraCount)
            algebras <- next
        algebras.[id] <- PhgAlgebraDesc(id, p, q, r, declNodeG, parityDimId, name)
        algebraCount <- id + 1
        id

    member _.PrepareNodes(sn: int) =
        nodeCount <- sn
        if sn > 0 then
            if nodeSupport.Length < sn then
                let cap = max sn (max 64 (nodeSupport.Length * 2))
                nodeSupport <- Array.zeroCreate<uint64> cap
                nodeAlgId <- Array.create cap -1s
                nodeParity <- Array.zeroCreate<byte> cap
                nodeHasSupport <- Array.zeroCreate<byte> cap
            else
                Array.Clear(nodeSupport, 0, sn)
                Array.Fill(nodeAlgId, -1s, 0, sn)
                Array.Clear(nodeParity, 0, sn)
                Array.Clear(nodeHasSupport, 0, sn)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.SetNodeSupport(g: int, algId: int, beta: uint64, parityState: byte) =
        if g >= 0 && g < nodeCount then
            nodeAlgId.[g] <- int16 algId
            nodeSupport.[g] <- beta
            nodeParity.[g] <- parityState
            nodeHasSupport.[g] <- 1uy

// ============================================================================
// 7. 2-Bit Access-Kind & Memory-Region Coeffect Store (`spec/access-kinds.md`, `spec/memory-regions.md`)
// ============================================================================

module PhgMemoryRegion =
    let [<Literal>] Unassigned = 0uy
    let [<Literal>] Stack      = 1uy
    let [<Literal>] Arena      = 2uy
    let [<Literal>] Peripheral = 3uy
    let [<Literal>] Sram       = 4uy
    let [<Literal>] Flash      = 5uy

/// Pooled flat SoA store carrying settled 2-bit `Permitted`/`Used` access masks (`AccessLattice.v`)
/// and memory region / scope-depth lifetime coeffects (`MemoryRegions.v`) per syntax node.
[<Sealed>]
type PhgAccessRegionStore() =
    let mutable permitted = Array.empty<byte>
    let mutable used = Array.empty<byte>
    let mutable regionKind = Array.empty<byte>
    let mutable scopeDepth = Array.empty<uint16>
    let mutable backingScopeDepth = Array.empty<uint16>
    let mutable nodeCount = 0

    member _.Permitted = permitted
    member _.Used = used
    member _.RegionKind = regionKind
    member _.ScopeDepth = scopeDepth
    member _.BackingScopeDepth = backingScopeDepth
    member _.NodeCount = nodeCount

    member _.Reset() =
        nodeCount <- 0

    member _.Prepare(sn: int) =
        nodeCount <- sn
        if sn > 0 then
            if permitted.Length < sn then
                let cap = max sn (max 256 (permitted.Length * 2))
                permitted <- Array.zeroCreate<byte> cap
                used <- Array.zeroCreate<byte> cap
                regionKind <- Array.zeroCreate<byte> cap
                scopeDepth <- Array.zeroCreate<uint16> cap
                backingScopeDepth <- Array.zeroCreate<uint16> cap
            else
                Array.Clear(permitted, 0, sn)
                Array.Clear(used, 0, sn)
                Array.Clear(regionKind, 0, sn)
                Array.Clear(scopeDepth, 0, sn)
                Array.Clear(backingScopeDepth, 0, sn)

// ============================================================================
// 8. Phase 4 Substrate Store: Platform Predicates, MMIO Evidence, JS Boundary Grade & Durability Coeffects
//    (`spec/platform-predicates.md`, `spec/javascript-boundary.md`, `spec/modular-blob-storage.md`,
//     `spec/namespace-storage.md`, `spec/credential-authority.md`)
// ============================================================================

/// 3-valued compile-time platform predicate state (`Phase4Substrates.v`).
module PhgPredState =
    let [<Literal>] Pending      = 0uy
    let [<Literal>] Established  = 1uy
    let [<Literal>] Contradicted = 2uy

/// Durability coeffect bitmask carried on the PHG (`modular-blob-storage.md` §7, `namespace-storage.md` §6).
module PhgDurabilityFlags =
    let [<Literal>] None              = 0x00uy
    let [<Literal>] SurvivesPowerLoss = 0x01uy
    let [<Literal>] AtomicWrite       = 0x02uy
    let [<Literal>] Sealed            = 0x04uy
    let [<Literal>] Chained           = 0x08uy
    let [<Literal>] Replayable        = 0x10uy
    let [<Literal>] Attenuated        = 0x20uy

/// Settled `ClefPredicate` declaration record stored as PHG codata.
[<Struct>]
type PhgPredicateEntry =
    val Name: string
    val State: byte
    val Source: string
    val DeclNodeG: int
    new(name, state, source, declNodeG) =
        { Name = name; State = state; Source = source; DeclNodeG = declNodeG }

/// Settled static MMIO access evidence recorded for each verified `Mmio.bind8/16/32` site.
[<Struct>]
type PhgMmioEvidence =
    val BindNodeG: int
    val GrantName: string
    val RegisterName: string
    val BaseAddress: uint64
    val Offset: uint32
    val WidthBytes: byte
    val PermMask: byte
    val PredicateName: string
    new(bindNodeG, grantName, registerName, baseAddress, offset, widthBytes, permMask, predicateName) =
        { BindNodeG = bindNodeG
          GrantName = grantName
          RegisterName = registerName
          BaseAddress = baseAddress
          Offset = offset
          WidthBytes = widthBytes
          PermMask = permMask
          PredicateName = predicateName }

/// Actor synchronous RPC wait classification (`spec/synchronous-rpc-liveness.md`).
module PhgWaitClass =
    let [<Literal>] AcyclicStatic        = 0uy
    let [<Literal>] OrderedCyclic        = 1uy
    let [<Literal>] UnresolvedRouting    = 2uy
    let [<Literal>] UnprovedWaitOrder    = 3uy
    let [<Literal>] RequestedSupervision = 4uy

/// Settled synchronous actor RPC wait-for classification site stored on the PHG.
[<Struct>]
type PhgRpcSite =
    val SiteNodeG: int
    val CallerActor: string
    val CalleeActor: string
    val WaitClass: byte
    val Priority: int
    val TimeoutMs: int
    new(siteNodeG, callerActor, calleeActor, waitClass, priority, timeoutMs) =
        { SiteNodeG = siteNodeG
          CallerActor = callerActor
          CalleeActor = calleeActor
          WaitClass = waitClass
          Priority = priority
          TimeoutMs = timeoutMs }

/// Settled inline module signature summary + `CallableInterfaceDigest` (`spec/namespace-and-module-signatures.md`).
[<Struct>]
type PhgSignatureEntry =
    val ModuleName: string
    val DeclNodeG: int
    val SignatureHash: uint64
    val CallableDigest: uint64
    val AbstractTypeCount: int
    val ExposedValCount: int
    new(moduleName, declNodeG, signatureHash, callableDigest, abstractTypeCount, exposedValCount) =
        { ModuleName = moduleName
          DeclNodeG = declNodeG
          SignatureHash = signatureHash
          CallableDigest = callableDigest
          AbstractTypeCount = abstractTypeCount
          ExposedValCount = exposedValCount }

/// Push-based `Observable<'T>` observer / fusion edge stored on the PHG (`spec/observable-computation.md` §6).
[<Struct>]
type PhgObservableEdge =
    val ObsNodeG: int
    val TargetNodeG: int
    val IsFusedToIncremental: bool
    new(obsNodeG, targetNodeG, isFusedToIncremental) =
        { ObsNodeG = obsNodeG
          TargetNodeG = targetNodeG
          IsFusedToIncremental = isFusedToIncremental }

/// Three-lane execution classification (`spec/fractional-permissions.md` §1, `FractionalPermissions.v`).
module PhgExecutionLane =
    let [<Literal>] Unclassified    = 0uy
    let [<Literal>] DContSequential = 1uy
    let [<Literal>] TensorParallel  = 2uy
    let [<Literal>] InetParallel    = 3uy

/// Compact-closed dual wire kind (`spec/negative-and-fractional-types.md`, `NegativeAndFractionalTypes.v`).
module PhgDualWireKind =
    let [<Literal>] NegWire  = 0uy
    let [<Literal>] FracWire = 1uy

/// Settled fractional split/join record for `use`/`use!` + `and!` (`FractionalPermissions.v`).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgFractionalJoin =
    val SplitNodeG: int
    val JoinNodeG: int
    val ResourceNodeG: int
    val ArmCount: int
    val SumNum: uint32
    val SumDen: uint32
    val IsBalanced: bool
    new(splitNodeG, joinNodeG, resourceNodeG, armCount, sumNum, sumDen, isBalanced) =
        { SplitNodeG = splitNodeG
          JoinNodeG = joinNodeG
          ResourceNodeG = resourceNodeG
          ArmCount = armCount
          SumNum = sumNum
          SumDen = sumDen
          IsBalanced = isBalanced }

/// Settled compact-closed `Neg<'A>` / `Frac<'A>` dual wire (`NegativeAndFractionalTypes.v`).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgDualWire =
    val ProducerNodeG: int
    val ConsumerNodeG: int
    val ValueExprG: int
    val WireKind: byte
    val DischargeTier: byte      // 0 = Tier-0 static elision, 1 = Tier-1 runtime Result, 2 = Tier-2 sat trap
    val IsCancelledStatically: bool
    new(producerNodeG, consumerNodeG, valueExprG, wireKind, dischargeTier, isCancelledStatically) =
        { ProducerNodeG = producerNodeG
          ConsumerNodeG = consumerNodeG
          ValueExprG = valueExprG
          WireKind = wireKind
          DischargeTier = dischargeTier
          IsCancelledStatically = isCancelledStatically }

/// Pooled flat SoA store carrying Boyland fractional permission shares (`QF_LRA`),
/// three-lane execution classification (`DCont`/`Tensor`/`Inet`), deterministic `use` cleanup sites,
/// and compact-closed `Neg<'A>`/`Frac<'A>` dual wires (zero allocation when unused!).
[<Sealed>]
type PhgFractionalStore() =
    let mutable shareNum = Array.empty<uint32>
    let mutable shareDen = Array.empty<uint32>
    let mutable splitRoot = Array.empty<int>
    let mutable laneClass = Array.empty<byte>
    let mutable useCleanupNodes = Array.empty<int>
    let mutable useCleanupCount = 0
    let mutable joins = Array.empty<PhgFractionalJoin>
    let mutable joinCount = 0
    let mutable dualWires = Array.empty<PhgDualWire>
    let mutable dualWireCount = 0
    let mutable nodeCount = 0
    let mutable isPrepared = false

    member _.ShareNum = shareNum
    member _.ShareDen = shareDen
    member _.SplitRoot = splitRoot
    member _.LaneClass = laneClass
    member _.UseCleanupNodes = useCleanupNodes
    member _.UseCleanupCount = useCleanupCount
    member _.Joins = joins
    member _.JoinCount = joinCount
    member _.DualWires = dualWires
    member _.DualWireCount = dualWireCount
    member _.NodeCount = nodeCount
    member _.IsPrepared = isPrepared

    member _.Reset() =
        useCleanupCount <- 0
        joinCount <- 0
        dualWireCount <- 0
        nodeCount <- 0
        isPrepared <- false

    member _.Prepare(sn: int) =
        nodeCount <- sn
        isPrepared <- true
        if sn > 0 then
            if shareNum.Length < sn then
                let cap = max sn (max 64 (shareNum.Length * 2))
                shareNum <- Array.zeroCreate<uint32> cap
                shareDen <- Array.zeroCreate<uint32> cap
                splitRoot <- Array.create cap -1
                laneClass <- Array.zeroCreate<byte> cap
            else
                Array.Clear(shareNum, 0, sn)
                Array.Clear(shareDen, 0, sn)
                Array.Fill(splitRoot, -1, 0, sn)
                Array.Clear(laneClass, 0, sn)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.SetShare(g: int, num: uint32, den: uint32, rootG: int) =
        if isPrepared && g >= 0 && g < nodeCount then
            shareNum.[g] <- num
            shareDen.[g] <- den
            splitRoot.[g] <- rootG

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.SetLane(g: int, lane: byte) =
        if isPrepared && g >= 0 && g < nodeCount then
            laneClass.[g] <- lane

    member _.GetLane(g: int) : byte =
        if isPrepared && g >= 0 && g < nodeCount then laneClass.[g] else PhgExecutionLane.Unclassified

    member _.AddUseCleanup(bindingNodeG: int) =
        let id = useCleanupCount
        if id >= useCleanupNodes.Length then
            let cap = max 8 (useCleanupNodes.Length * 2)
            let next = Array.zeroCreate<int> cap
            if useCleanupCount > 0 then Array.Copy(useCleanupNodes, 0, next, 0, useCleanupCount)
            useCleanupNodes <- next
        useCleanupNodes.[id] <- bindingNodeG
        useCleanupCount <- id + 1

    member _.AddJoin(entry: PhgFractionalJoin) : int =
        let id = joinCount
        if id >= joins.Length then
            let cap = max 8 (joins.Length * 2)
            let next = Array.zeroCreate<PhgFractionalJoin> cap
            if joinCount > 0 then Array.Copy(joins, 0, next, 0, joinCount)
            joins <- next
        joins.[id] <- entry
        joinCount <- id + 1
        id

    member _.AddDualWire(wire: PhgDualWire) : int =
        let id = dualWireCount
        if id >= dualWires.Length then
            let cap = max 8 (dualWires.Length * 2)
            let next = Array.zeroCreate<PhgDualWire> cap
            if dualWireCount > 0 then Array.Copy(dualWires, 0, next, 0, dualWireCount)
            dualWires <- next
        dualWires.[id] <- wire
        dualWireCount <- id + 1
        id

    member _.IsStaticallyCancelled(siteNodeG: int) : bool =
        let mutable i = 0
        let mutable found = false
        while i < dualWireCount && not found do
            let w = dualWires.[i]
            if (w.ConsumerNodeG = siteNodeG || w.ProducerNodeG = siteNodeG) && w.IsCancelledStatically then
                found <- true
            i <- i + 1
        found

/// Clause kind tags for RFC 0004 erasable contracts (`spec/erasable-contracts.md`)
/// plus reserved post-bootstrap T3/T4 theorem and relational clause slots.
module PhgContractClauseKind =
    // Tier 1 / Tier 2 (active, RFC 0004)
    let [<Literal>] Require   = 0uy
    let [<Literal>] Ensure    = 1uy
    let [<Literal>] Prove     = 2uy
    let [<Literal>] Check     = 3uy
    let [<Literal>] Invariant = 4uy
    let [<Literal>] Decreases = 5uy
    // Tier 3 / Tier 4 reserved slots (post-bootstrap inline proofs & relational judgments)
    let [<Literal>] ReservedTheoremDecl       = 6uy
    let [<Literal>] ReservedTheoremApp        = 7uy
    let [<Literal>] ReservedForallQuant       = 8uy
    let [<Literal>] ReservedRelationalEq      = 9uy
    let [<Literal>] ReservedTraceProperty     = 10uy
    let [<Literal>] ReservedDistributionBound = 11uy

/// Discharge status tags for RFC 0004 erasable contracts + reserved T3/T4 kernel/product-PHG statuses.
module PhgContractDischarge =
    let [<Literal>] Proved                 = 0uy
    let [<Literal>] DynamicCheck           = 1uy
    let [<Literal>] Refuted                = 2uy
    let [<Literal>] Unsettled              = 3uy
    let [<Literal>] AssumedBoundary        = 4uy
    let [<Literal>] ReservedKernelVerified = 5uy
    let [<Literal>] ReservedProductPhg     = 6uy

/// Feature flags for FPHGIDX4 header (`SchemaVersion` + T3/T4 extension bitmask).
module PhgContractFeatureFlags =
    let [<Literal>] None             = 0us
    let [<Literal>] HasContracts     = 0x0001us
    let [<Literal>] ReservedTheorems = 0x0002us
    let [<Literal>] ReservedRelation = 0x0004us

/// Flat 24-byte naturally aligned contract record (zero heap strings!).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgContractEntry =
    val OwnerNodeId: int
    val ClauseNodeId: int
    val PredNodeId: int
    val ElseNodeId: int
    val KindAndStatus: int // bits 0..7: clauseKind, bits 8..15: discharge, bits 16..23: flags
    val AuxNodeId: int
    new(ownerNodeId: int, clauseNodeId: int, predNodeId: int, elseNodeId: int, clauseKind: byte, discharge: byte, flags: byte, auxNodeId: int) =
        { OwnerNodeId = ownerNodeId
          ClauseNodeId = clauseNodeId
          PredNodeId = predNodeId
          ElseNodeId = elseNodeId
          KindAndStatus = int clauseKind ||| (int discharge <<< 8) ||| (int flags <<< 16)
          AuxNodeId = auxNodeId }
    member inline this.ClauseKind : byte = byte (this.KindAndStatus &&& 0xFF)
    member inline this.Discharge : byte = byte ((this.KindAndStatus >>> 8) &&& 0xFF)
    member inline this.Flags : byte = byte ((this.KindAndStatus >>> 16) &&& 0xFF)

/// Lazy pooled flat SoA store for RFC 0004 erasable contracts (zero allocation when unused!).
[<Sealed>]
type PhgContractStore() =
    let mutable entries = Array.empty<PhgContractEntry>
    let mutable entryCount = 0
    let mutable elidedChecks = Array.empty<int>
    let mutable elidedCheckCount = 0
    let mutable namedRequires = Array.empty<int>
    let mutable namedRequireCount = 0
    let mutable namedProves = Array.empty<int>
    let mutable namedProveCount = 0

    member _.Entries = entries
    member _.EntryCount = entryCount
    member _.ElidedChecks = elidedChecks
    member _.ElidedCheckCount = elidedCheckCount
    member _.NamedRequires = namedRequires
    member _.NamedRequireCount = namedRequireCount
    member _.NamedProves = namedProves
    member _.NamedProveCount = namedProveCount

    member _.Reset() =
        entryCount <- 0
        elidedCheckCount <- 0
        namedRequireCount <- 0
        namedProveCount <- 0

    member _.AddClause(ownerNodeId: int, clauseNodeId: int, predNodeId: int, elseNodeId: int, clauseKind: byte, discharge: byte, flags: byte, auxNodeId: int) : int =
        let idx = entryCount
        if idx >= entries.Length then
            let newCap = if entries.Length = 0 then 16 else entries.Length * 2
            Array.Resize(&entries, newCap)
        entries.[idx] <- PhgContractEntry(ownerNodeId, clauseNodeId, predNodeId, elseNodeId, clauseKind, discharge, flags, auxNodeId)
        entryCount <- idx + 1
        idx

    member _.MarkCheckElided(checkNodeId: int) =
        let idx = elidedCheckCount
        if idx >= elidedChecks.Length then
            let newCap = if elidedChecks.Length = 0 then 8 else elidedChecks.Length * 2
            Array.Resize(&elidedChecks, newCap)
        elidedChecks.[idx] <- checkNodeId
        elidedCheckCount <- idx + 1

    member _.IsCheckElided(checkNodeId: int) : bool =
        let mutable i = 0
        let mutable found = false
        while i < elidedCheckCount && not found do
            if elidedChecks.[i] = checkNodeId then found <- true
            i <- i + 1
        found

    member _.AddNamedRequire(bindingNodeId: int) =
        let idx = namedRequireCount
        if idx >= namedRequires.Length then
            let newCap = if namedRequires.Length = 0 then 8 else namedRequires.Length * 2
            Array.Resize(&namedRequires, newCap)
        namedRequires.[idx] <- bindingNodeId
        namedRequireCount <- idx + 1

    member _.IsNamedRequire(bindingNodeId: int) : bool =
        let mutable i = 0
        let mutable found = false
        while i < namedRequireCount && not found do
            if namedRequires.[i] = bindingNodeId then found <- true
            i <- i + 1
        found

    member _.AddNamedProve(bindingNodeId: int) =
        let idx = namedProveCount
        if idx >= namedProves.Length then
            let newCap = if namedProves.Length = 0 then 8 else namedProves.Length * 2
            Array.Resize(&namedProves, newCap)
        namedProves.[idx] <- bindingNodeId
        namedProveCount <- idx + 1

    member _.IsNamedProve(bindingNodeId: int) : bool =
        let mutable i = 0
        let mutable found = false
        while i < namedProveCount && not found do
            if namedProves.[i] = bindingNodeId then found <- true
            i <- i + 1
        found

/// Pooled flat SoA store carrying Phase 4 & Phase 5 substrate codata (zero allocation when unused!).
[<Sealed>]
type PhgSubstrateStore() =
    let mutable predicates = Array.empty<PhgPredicateEntry>
    let mutable predicateCount = 0
    let mutable mmioBindings = Array.empty<PhgMmioEvidence>
    let mutable mmioBindingCount = 0
    let mutable rpcSites = Array.empty<PhgRpcSite>
    let mutable rpcSiteCount = 0
    let mutable signatures = Array.empty<PhgSignatureEntry>
    let mutable signatureCount = 0
    let mutable observableEdges = Array.empty<PhgObservableEdge>
    let mutable observableEdgeCount = 0
    let mutable boundaryGrade = Array.empty<byte>
    let mutable durabilityFlags = Array.empty<byte>
    let mutable nodeCount = 0
    let fractional = PhgFractionalStore()
    let contracts = PhgContractStore()

    member _.Predicates = predicates
    member _.PredicateCount = predicateCount
    member _.MmioBindings = mmioBindings
    member _.MmioBindingCount = mmioBindingCount
    member _.RpcSites = rpcSites
    member _.RpcSiteCount = rpcSiteCount
    member _.Signatures = signatures
    member _.SignatureCount = signatureCount
    member _.ObservableEdges = observableEdges
    member _.ObservableEdgeCount = observableEdgeCount
    member _.BoundaryGrade = boundaryGrade
    member _.DurabilityFlags = durabilityFlags
    member _.NodeCount = nodeCount
    member _.Fractional = fractional
    member _.Contracts = contracts

    member _.Reset() =
        predicateCount <- 0
        mmioBindingCount <- 0
        rpcSiteCount <- 0
        signatureCount <- 0
        observableEdgeCount <- 0
        nodeCount <- 0

    member _.PrepareNodes(sn: int) =
        nodeCount <- sn
        if sn > 0 then
            if boundaryGrade.Length < sn then
                let cap = max sn (max 64 (boundaryGrade.Length * 2))
                boundaryGrade <- Array.zeroCreate<byte> cap
                durabilityFlags <- Array.zeroCreate<byte> cap
            else
                Array.Clear(boundaryGrade, 0, sn)
                Array.Clear(durabilityFlags, 0, sn)

    member _.AddPredicate(entry: PhgPredicateEntry) : int =
        let id = predicateCount
        if id >= predicates.Length then
            let cap = max 8 (predicates.Length * 2)
            let next = Array.zeroCreate<PhgPredicateEntry> cap
            if predicateCount > 0 then Array.Copy(predicates, 0, next, 0, predicateCount)
            predicates <- next
        predicates.[id] <- entry
        predicateCount <- id + 1
        id

    member _.AddMmioEvidence(ev: PhgMmioEvidence) : int =
        let id = mmioBindingCount
        if id >= mmioBindings.Length then
            let cap = max 8 (mmioBindings.Length * 2)
            let next = Array.zeroCreate<PhgMmioEvidence> cap
            if mmioBindingCount > 0 then Array.Copy(mmioBindings, 0, next, 0, mmioBindingCount)
            mmioBindings <- next
        mmioBindings.[id] <- ev
        mmioBindingCount <- id + 1
        id

    member _.AddRpcSite(site: PhgRpcSite) : int =
        let id = rpcSiteCount
        if id >= rpcSites.Length then
            let cap = max 8 (rpcSites.Length * 2)
            let next = Array.zeroCreate<PhgRpcSite> cap
            if rpcSiteCount > 0 then Array.Copy(rpcSites, 0, next, 0, rpcSiteCount)
            rpcSites <- next
        rpcSites.[id] <- site
        rpcSiteCount <- id + 1
        id

    member _.AddSignature(entry: PhgSignatureEntry) : int =
        let id = signatureCount
        if id >= signatures.Length then
            let cap = max 8 (signatures.Length * 2)
            let next = Array.zeroCreate<PhgSignatureEntry> cap
            if signatureCount > 0 then Array.Copy(signatures, 0, next, 0, signatureCount)
            signatures <- next
        signatures.[id] <- entry
        signatureCount <- id + 1
        id

    member _.AddObservableEdge(edge: PhgObservableEdge) : int =
        let id = observableEdgeCount
        if id >= observableEdges.Length then
            let cap = max 8 (observableEdges.Length * 2)
            let next = Array.zeroCreate<PhgObservableEdge> cap
            if observableEdgeCount > 0 then Array.Copy(observableEdges, 0, next, 0, observableEdgeCount)
            observableEdges <- next
        observableEdges.[id] <- edge
        observableEdgeCount <- id + 1
        id

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.SetBoundaryGrade(g: int, grade: byte) =
        if g >= 0 && g < nodeCount then
            if grade > boundaryGrade.[g] then boundaryGrade.[g] <- grade

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.OrDurability(g: int, flags: byte) =
        if g >= 0 && g < nodeCount then
            durabilityFlags.[g] <- durabilityFlags.[g] ||| flags

    member _.TryGetPredicate(name: string) : ValueOption<PhgPredicateEntry> =
        let mutable i = 0
        let mutable found = ValueNone
        while i < predicateCount && found.IsNone do
            if String.Equals(predicates.[i].Name, name, StringComparison.Ordinal) then
                found <- ValueSome predicates.[i]
            i <- i + 1
        found

    member _.TryGetMmioEvidence(bindNodeG: int) : ValueOption<PhgMmioEvidence> =
        let mutable i = 0
        let mutable found = ValueNone
        while i < mmioBindingCount && found.IsNone do
            if mmioBindings.[i].BindNodeG = bindNodeG then
                found <- ValueSome mmioBindings.[i]
            i <- i + 1
        found
