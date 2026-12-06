module Fidelity.PHG.PhgTypeStore

open System
open System.Runtime.CompilerServices
open System.Text

/// Compact 1-byte type kind codes for the Fidelity.PHG Native Type Universe (NTU + HM).
module PhgTypeKind =
    // Primitives & NTU Seals (0..22)
    let [<Literal>] Unit       = 0uy
    let [<Literal>] Bool       = 1uy
    let [<Literal>] Char       = 2uy
    let [<Literal>] String     = 3uy
    let [<Literal>] Int8       = 4uy
    let [<Literal>] UInt8      = 5uy
    let [<Literal>] Int16      = 6uy
    let [<Literal>] UInt16     = 7uy
    let [<Literal>] Int32      = 8uy
    let [<Literal>] UInt32     = 9uy
    let [<Literal>] Int64      = 10uy
    let [<Literal>] UInt64     = 11uy
    let [<Literal>] NativeInt  = 12uy   // Pointer-width signed seal
    let [<Literal>] UNativeInt = 13uy   // Pointer-width unsigned seal
    let [<Literal>] Int        = 14uy   // Register-width signed seal (Clef `int`)
    let [<Literal>] UInt       = 15uy   // Register-width unsigned seal
    let [<Literal>] Float32    = 16uy
    let [<Literal>] Float64    = 17uy
    let [<Literal>] Decimal    = 18uy
    let [<Literal>] Void       = 19uy
    let [<Literal>] ByteArray  = 20uy
    let [<Literal>] Error      = 21uy
    let [<Literal>] Unknown    = 22uy

    // Compound & Polymorphic Types (30..45)
    let [<Literal>] TypeVar    = 30uy   // Data0 = scope level (or generic marker), Data1 = varId
    let [<Literal>] Fun        = 31uy   // Data0 = argTypeId, Data1 = retTypeId
    let [<Literal>] Tuple      = 32uy   // Data0 = argsStart, Data1 = argsCount
    let [<Literal>] Array      = 33uy   // Data0 = elemTypeId, Data1 = rank
    let [<Literal>] List       = 34uy   // Data0 = elemTypeId, Data1 = 0
    let [<Literal>] Seq        = 35uy   // Data0 = elemTypeId, Data1 = 0
    let [<Literal>] Option     = 36uy   // Data0 = elemTypeId, Data1 = 0
    let [<Literal>] Result     = 37uy   // Data0 = okTypeId, Data1 = errTypeId
    let [<Literal>] ByRef      = 38uy   // Data0 = elemTypeId, Data1 = 0 (byref/RW), 1 (inref/RO), 2 (outref/WO)
    let [<Literal>] NativePtr  = 39uy   // Data0 = elemTypeId, Data1 = 0
    let [<Literal>] Record     = 40uy   // Data0 = symbolId, Data1 = argsPack
    let [<Literal>] Union      = 41uy   // Data0 = symbolId, Data1 = argsPack
    let [<Literal>] Enum       = 42uy   // Data0 = symbolId, Data1 = underlyingTypeId
    let [<Literal>] Measure    = 43uy   // Data0 = baseTypeId, Data1 = dimId
    let [<Literal>] NamedApp   = 44uy   // Data0 = symbolId, Data1 = (argsStart <<< 8) ||| argsCount
    let [<Literal>] Map        = 45uy   // Data0 = keyTypeId, Data1 = valTypeId
    let [<Literal>] Set        = 46uy   // Data0 = elemTypeId, Data1 = 0
    let [<Literal>] Async      = 47uy   // Data0 = resTypeId, Data1 = 0
    let [<Literal>] CHandle    = 48uy   // Data0 = phantomMarkerTypeId, Data1 = 0 (opaque non-null foreign handle)
    let [<Literal>] FnPtr      = 49uy   // Data0 = fnTypeId, Data1 = 0 (opaque non-null C/top-level function pointer)
    let [<Literal>] ReadOnlyView = 50uy // Data0 = elemTypeId, Data1 = 0 (borrowed read-only bounded view)
    let [<Literal>] ExprQuote  = 51uy   // Data0 = innerTypeId, Data1 = 0 (compile-time quoted descriptor Expr<'T>)
    let [<Literal>] View       = 52uy   // Data0 = elemTypeId, Data1 = accessMask (3=RW, 1=RO, 2=WO)
    let [<Literal>] Arena      = 53uy   // Data0 = elemTypeId, Data1 = 0 (bump-allocated region arena)
    let [<Literal>] Multivector = 54uy  // Data0 = algebraId, Data1 = parityDimId (0=even, >0=odd/parity, -1=any)
    let [<Literal>] Incremental = 55uy  // Data0 = elemTypeId, Data1 = 0 (canonical compiler-known Incremental<'T>; Memo<'T> is its alias)
    let [<Literal>] Signal     = 56uy   // Data0 = elemTypeId, Data1 = 0 (Ranvier reactive source cell Signal<'T>)
    let [<Literal>] Effect     = 57uy   // Data0 = 0, Data1 = 0 (Ranvier reactive observer Effect handle)
    let [<Literal>] Store      = 58uy   // Data0 = elemTypeId, Data1 = 0 (per-field reactive Store<'T>)
    let [<Literal>] Owner      = 59uy   // Data0 = 0, Data1 = 0 (Ranvier ownership scope Owner)
    let [<Literal>] JsValue    = 60uy   // Data0 = 0, Data1 = 0 (opaque foreign JavaScript value; no subsumption)
    let [<Literal>] JsRef      = 61uy   // Data0 = elemTypeId, Data1 = 0 (typed foreign JavaScript handle; no subsumption)
    let [<Literal>] MbsHandle  = 62uy   // Data0 = recordTypeId, Data1 = 0 (opaque Modular Blob Storage handle)
    let [<Literal>] CredToken  = 63uy   // Data0 = 0, Data1 = 0 (attenuated Credential Authority capability token)
    let [<Literal>] Observable = 64uy   // Data0 = elemTypeId, Data1 = 0 (push-based event stream Observable<'T>)
    let [<Literal>] Subscription = 65uy // Data0 = 0, Data1 = 0 (owner-scoped deterministic Subscription handle)
    let [<Literal>] ActorRef   = 66uy   // Data0 = msgTypeId, Data1 = 0 (actor handle ActorRef<'Msg>)
    let [<Literal>] ReplyChannel = 67uy // Data0 = replyTypeId, Data1 = 0 (synchronous RPC reply channel)
    let [<Literal>] Neg        = 68uy   // Data0 = innerTypeId, Data1 = 0 (compact-closed additive dual Neg<'A>)
    let [<Literal>] Frac       = 69uy   // Data0 = innerTypeId, Data1 = 0 (value-indexed multiplicative dual Frac<'A>)

/// Pre-interned canonical primitive TypeIds (indices 0..22 in every PhgTypeStore).
module PrimType =
    let [<Literal>] Unit       = 0
    let [<Literal>] Bool       = 1
    let [<Literal>] Char       = 2
    let [<Literal>] String     = 3
    let [<Literal>] Int8       = 4
    let [<Literal>] UInt8      = 5
    let [<Literal>] Int16      = 6
    let [<Literal>] UInt16     = 7
    let [<Literal>] Int32      = 8
    let [<Literal>] UInt32     = 9
    let [<Literal>] Int64      = 10
    let [<Literal>] UInt64     = 11
    let [<Literal>] NativeInt  = 12
    let [<Literal>] UNativeInt = 13
    let [<Literal>] Int        = 14
    let [<Literal>] UInt       = 15
    let [<Literal>] Float32    = 16
    let [<Literal>] Float64    = 17
    let [<Literal>] Decimal    = 18
    let [<Literal>] Void       = 19
    let [<Literal>] ByteArray  = 20
    let [<Literal>] Error      = 21
    let [<Literal>] Unknown    = 22
    let [<Literal>] PrimCount  = 23

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline isIntegerKind (k: byte) : bool =
    k >= PhgTypeKind.Int8 && k <= PhgTypeKind.UInt

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline isNumericKind (k: byte) : bool =
    k >= PhgTypeKind.Int8 && k <= PhgTypeKind.Decimal

/// Detailed unification outcome codes (zero allocation, maps 1-to-1 to CCS8003/CCS8005/CCS8006/CCS8007/CCS8040!).
module UnifyStatus =
    let [<Literal>] Ok              = 0uy
    let [<Literal>] TypeMismatch    = 1uy // CCS8003 / CCS0001
    let [<Literal>] InfiniteType    = 2uy // CCS8005
    let [<Literal>] TupleMismatch   = 3uy // CCS8006
    let [<Literal>] ByrefMismatch   = 4uy // CCS8007
    let [<Literal>] MeasureMismatch = 5uy // CCS8040
    let [<Literal>] ParityMismatch  = 6uy // CLEF9620
    let [<Literal>] AccessMismatch  = 7uy // CCS8022

/// Flat Struct-of-Arrays NTU + Hindley-Milner Type Pool with path-compressed array Union-Find.
/// Zero `Map`, zero per-type-variable heap ref cells, reusable via `Reset()` for pooled checking!
[<Sealed>]
type PhgTypeStore(?initialCap: int) =
    let initCap = max 64 (defaultArg initialCap 256)
    let mutable kinds = GC.AllocateUninitializedArray<byte> initCap
    let mutable data0 = GC.AllocateUninitializedArray<int> initCap
    let mutable data1 = GC.AllocateUninitializedArray<int> initCap
    let mutable ufParent = GC.AllocateUninitializedArray<int> initCap
    let mutable count = 0

    let mutable args = GC.AllocateUninitializedArray<int>(max 64 (initCap / 2))
    let mutable argCount = 0

    // Reusable flat scratch map for HM instantiation (varId -> freshTypeId, stamp-cleared in O(1)!)
    let mutable instStamp = Array.zeroCreate<int> initCap
    let mutable instMap = GC.AllocateUninitializedArray<int> initCap
    let mutable curStamp = 1
    let mutable instScratch = GC.AllocateUninitializedArray<int> 64
    let mutable instSp = 0

    let initPrims () =
        for i = 0 to PrimType.PrimCount - 1 do
            kinds.[i] <- byte i
            data0.[i] <- 0
            data1.[i] <- 0
            ufParent.[i] <- i
        count <- PrimType.PrimCount
        argCount <- 0

    do initPrims ()

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private _.GrowTypes(need: int) =
        let mutable cap = max 64 (kinds.Length * 2)
        while cap < need do cap <- cap * 2
        let nk = GC.AllocateUninitializedArray<byte> cap
        let nd0 = GC.AllocateUninitializedArray<int> cap
        let nd1 = GC.AllocateUninitializedArray<int> cap
        let nuf = GC.AllocateUninitializedArray<int> cap
        Array.Copy(kinds, 0, nk, 0, count)
        Array.Copy(data0, 0, nd0, 0, count)
        Array.Copy(data1, 0, nd1, 0, count)
        Array.Copy(ufParent, 0, nuf, 0, count)
        kinds <- nk; data0 <- nd0; data1 <- nd1; ufParent <- nuf
        if instStamp.Length < cap then
            let ns = Array.zeroCreate<int> cap
            let nm = GC.AllocateUninitializedArray<int> cap
            Array.Copy(instStamp, 0, ns, 0, instStamp.Length)
            Array.Copy(instMap, 0, nm, 0, instMap.Length)
            instStamp <- ns; instMap <- nm

    [<MethodImpl(MethodImplOptions.NoInlining)>]
    member private _.GrowArgs(need: int) =
        let mutable cap = max 64 (args.Length * 2)
        while cap < need do cap <- cap * 2
        let na = GC.AllocateUninitializedArray<int> cap
        Array.Copy(args, 0, na, 0, argCount)
        args <- na

    /// Reset pool to canonical primitives in O(1) for zero-allocation workspace reuse!
    member _.Reset() =
        initPrims ()
        curStamp <- curStamp + 1
        if curStamp > 1_000_000_000 then
            Array.Clear(instStamp, 0, instStamp.Length)
            curStamp <- 1

    /// Reset pool back to a pre-interned prelude watermark in O(preludeTypes) with zero allocations!
    member _.ResetTo(savedCount: int, savedArgCount: int) =
        let limit = min savedCount count
        for i = PrimType.PrimCount to limit - 1 do
            ufParent.[i] <- i
        count <- savedCount
        argCount <- savedArgCount
        curStamp <- curStamp + 1
        if curStamp > 1_000_000_000 then
            Array.Clear(instStamp, 0, instStamp.Length)
            curStamp <- 1

    member _.Count = count
    member _.ArgCount = argCount
    member _.Kinds = kinds
    member _.Data0 = data0
    member _.Data1 = data1
    member _.UfParent = ufParent
    member _.Args = args

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.Alloc(kind: byte, d0: int, d1: int) : int =
        let id = count
        if id >= kinds.Length then this.GrowTypes(id + 1)
        kinds.[id] <- kind
        data0.[id] <- d0
        data1.[id] <- d1
        ufParent.[id] <- id
        count <- id + 1
        id

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.FreshVar(level: int) : int =
        let id = count
        this.Alloc(PhgTypeKind.TypeVar, level, id)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.MakeFun(argTy: int, retTy: int) : int =
        this.Alloc(PhgTypeKind.Fun, argTy, retTy)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.MakeUnary(kind: byte, elemTy: int, extra: int) : int =
        this.Alloc(kind, elemTy, extra)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.MakeResult(okTy: int, errTy: int) : int =
        this.Alloc(PhgTypeKind.Result, okTy, errTy)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.MakeMap(keyTy: int, valTy: int) : int =
        this.Alloc(PhgTypeKind.Map, keyTy, valTy)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.MakeMeasure(baseTy: int, dimId: int) : int =
        this.Alloc(PhgTypeKind.Measure, baseTy, dimId)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.MakeNamed(kind: byte, symId: int, extra: int) : int =
        this.Alloc(kind, symId, extra)

    member this.MakeTuple(elems: ReadOnlySpan<int>) : int =
        let s = argCount
        let n = elems.Length
        if s + n > args.Length then this.GrowArgs(s + n)
        for i = 0 to n - 1 do args.[s + i] <- elems.[i]
        argCount <- s + n
        this.Alloc(PhgTypeKind.Tuple, s, n)

    member this.MakeNamedApp(symId: int, typeArgs: ReadOnlySpan<int>) : int =
        let s = argCount
        let n = typeArgs.Length
        if s + n > args.Length then this.GrowArgs(s + n)
        for i = 0 to n - 1 do args.[s + i] <- typeArgs.[i]
        argCount <- s + n
        this.Alloc(PhgTypeKind.NamedApp, symId, (s <<< 8) ||| (n &&& 0xFF))

    /// Iterative path-compressed Union-Find lookup.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.Find(ty: int) : int =
        if uint ty < uint PrimType.PrimCount then ty
        elif ty < 0 || ty >= count then PrimType.Unknown
        else
            let mutable r = ty
            while ufParent.[r] <> r do
                r <- ufParent.[r]
            let mutable cur = ty
            while ufParent.[cur] <> r do
                let next = ufParent.[cur]
                ufParent.[cur] <- r
                cur <- next
            r

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.KindOf(ty: int) : byte =
        if uint ty < uint PrimType.PrimCount then byte ty
        else kinds.[this.Find(ty)]

    /// Bounded occurs check + scope level lowering for sound HM generalization.
    member private this.OccursAndAdjustLevel(varId: int, targetLevel: int, ty: int, depth: int) : bool =
        if depth > 64 then false
        else
            let r = this.Find(ty)
            if r = varId then true
            else
                match kinds.[r] with
                | PhgTypeKind.TypeVar ->
                    if data0.[r] > targetLevel then data0.[r] <- targetLevel
                    false
                | PhgTypeKind.Fun | PhgTypeKind.Result | PhgTypeKind.Map ->
                    this.OccursAndAdjustLevel(varId, targetLevel, data0.[r], depth + 1) ||
                    this.OccursAndAdjustLevel(varId, targetLevel, data1.[r], depth + 1)
                | PhgTypeKind.Array | PhgTypeKind.List | PhgTypeKind.Seq | PhgTypeKind.Set | PhgTypeKind.Async
                | PhgTypeKind.Option | PhgTypeKind.ByRef | PhgTypeKind.NativePtr | PhgTypeKind.Measure
                | PhgTypeKind.CHandle | PhgTypeKind.FnPtr | PhgTypeKind.ReadOnlyView | PhgTypeKind.ExprQuote
                | PhgTypeKind.View | PhgTypeKind.Arena
                | PhgTypeKind.Incremental | PhgTypeKind.Signal | PhgTypeKind.Store
                | PhgTypeKind.JsRef | PhgTypeKind.MbsHandle
                | PhgTypeKind.Observable | PhgTypeKind.ActorRef | PhgTypeKind.ReplyChannel
                | PhgTypeKind.Neg | PhgTypeKind.Frac ->
                    this.OccursAndAdjustLevel(varId, targetLevel, data0.[r], depth + 1)
                | PhgTypeKind.Tuple ->
                    let s, n = data0.[r], data1.[r]
                    let mutable hit = false
                    let mutable i = 0
                    while i < n && not hit do
                        hit <- this.OccursAndAdjustLevel(varId, targetLevel, args.[s + i], depth + 1)
                        i <- i + 1
                    hit
                | PhgTypeKind.NamedApp ->
                    let pack = data1.[r]
                    let s, n = pack >>> 8, pack &&& 0xFF
                    let mutable hit = false
                    let mutable i = 0
                    while i < n && not hit do
                        hit <- this.OccursAndAdjustLevel(varId, targetLevel, args.[s + i], depth + 1)
                        i <- i + 1
                    hit
                | _ -> false

    /// HM + NTU unification over flat Union-Find arrays returning exact `UnifyStatus` (zero allocation!).
    member this.UnifyEx(t1: int, t2: int) : byte =
        let rec unifyRec (a: int) (b: int) (depth: int) : byte =
            if depth > 64 then UnifyStatus.Ok
            else
                let r1 = this.Find(a)
                let r2 = this.Find(b)
                if r1 = r2 then UnifyStatus.Ok
                else
                    let k1 = kinds.[r1]
                    let k2 = kinds.[r2]
                    if k1 = PhgTypeKind.Error || k2 = PhgTypeKind.Error ||
                       k1 = PhgTypeKind.Unknown || k2 = PhgTypeKind.Unknown then
                        UnifyStatus.Ok
                    elif k1 = PhgTypeKind.TypeVar then
                        if this.OccursAndAdjustLevel(r1, data0.[r1], r2, 0) then UnifyStatus.InfiniteType
                        else ufParent.[r1] <- r2; UnifyStatus.Ok
                    elif k2 = PhgTypeKind.TypeVar then
                        if this.OccursAndAdjustLevel(r2, data0.[r2], r1, 0) then UnifyStatus.InfiniteType
                        else ufParent.[r2] <- r1; UnifyStatus.Ok
                    elif k1 = k2 then
                        match k1 with
                        | PhgTypeKind.Fun | PhgTypeKind.Result | PhgTypeKind.Map ->
                            let s0 = unifyRec data0.[r1] data0.[r2] (depth + 1)
                            if s0 <> UnifyStatus.Ok then s0
                            else unifyRec data1.[r1] data1.[r2] (depth + 1)
                        | PhgTypeKind.Array ->
                            if data1.[r1] <> data1.[r2] then UnifyStatus.TypeMismatch
                            else unifyRec data0.[r1] data0.[r2] (depth + 1)
                        | PhgTypeKind.ByRef ->
                            if data1.[r1] <> data1.[r2] then UnifyStatus.ByrefMismatch
                            else unifyRec data0.[r1] data0.[r2] (depth + 1)
                        | PhgTypeKind.List | PhgTypeKind.Seq | PhgTypeKind.Set | PhgTypeKind.Async | PhgTypeKind.Option | PhgTypeKind.NativePtr
                        | PhgTypeKind.CHandle | PhgTypeKind.FnPtr | PhgTypeKind.ReadOnlyView | PhgTypeKind.ExprQuote | PhgTypeKind.Arena
                        | PhgTypeKind.Incremental | PhgTypeKind.Signal | PhgTypeKind.Store
                        | PhgTypeKind.JsRef | PhgTypeKind.MbsHandle
                        | PhgTypeKind.Observable | PhgTypeKind.ActorRef | PhgTypeKind.ReplyChannel
                        | PhgTypeKind.Neg | PhgTypeKind.Frac ->
                            unifyRec data0.[r1] data0.[r2] (depth + 1)
                        | PhgTypeKind.Effect | PhgTypeKind.Owner
                        | PhgTypeKind.JsValue | PhgTypeKind.CredToken | PhgTypeKind.Subscription ->
                            UnifyStatus.Ok
                        | PhgTypeKind.View ->
                            if data1.[r1] <> data1.[r2] then UnifyStatus.AccessMismatch
                            else unifyRec data0.[r1] data0.[r2] (depth + 1)
                        | PhgTypeKind.Multivector ->
                            // spec/grade-discipline.md §7.8 (distinct algebra identity) & §2.3 (exact parity -> CLEF9620)
                            if data0.[r1] <> data0.[r2] then UnifyStatus.TypeMismatch
                            elif data1.[r1] >= 0 && data1.[r2] >= 0 && data1.[r1] <> data1.[r2] then UnifyStatus.ParityMismatch
                            else UnifyStatus.Ok
                        | PhgTypeKind.Measure ->
                            if data1.[r1] <> data1.[r2] then UnifyStatus.MeasureMismatch
                            else unifyRec data0.[r1] data0.[r2] (depth + 1)
                        | PhgTypeKind.Tuple ->
                            let s1, n1 = data0.[r1], data1.[r1]
                            let s2, n2 = data0.[r2], data1.[r2]
                            if n1 <> n2 then UnifyStatus.TupleMismatch
                            else
                                let mutable st = UnifyStatus.Ok
                                let mutable i = 0
                                while i < n1 && st = UnifyStatus.Ok do
                                    st <- unifyRec args.[s1 + i] args.[s2 + i] (depth + 1)
                                    i <- i + 1
                                st
                        | PhgTypeKind.Record | PhgTypeKind.Union | PhgTypeKind.Enum ->
                            if data0.[r1] = data0.[r2] then UnifyStatus.Ok else UnifyStatus.TypeMismatch
                        | PhgTypeKind.NamedApp ->
                            if data0.[r1] <> data0.[r2] then UnifyStatus.TypeMismatch
                            else
                                let p1, p2 = data1.[r1], data1.[r2]
                                let s1, n1 = p1 >>> 8, p1 &&& 0xFF
                                let s2, n2 = p2 >>> 8, p2 &&& 0xFF
                                if n1 <> n2 then UnifyStatus.TypeMismatch
                                else
                                    let mutable st = UnifyStatus.Ok
                                    let mutable i = 0
                                    while i < n1 && st = UnifyStatus.Ok do
                                        st <- unifyRec args.[s1 + i] args.[s2 + i] (depth + 1)
                                        i <- i + 1
                                    st
                        | _ -> UnifyStatus.Ok
                    elif (k1 = PhgTypeKind.Int && (k2 = PhgTypeKind.Int32 || k2 = PhgTypeKind.Int64)) ||
                         ((k1 = PhgTypeKind.Int32 || k1 = PhgTypeKind.Int64) && k2 = PhgTypeKind.Int) then
                        UnifyStatus.Ok
                    elif (k1 = PhgTypeKind.UInt && (k2 = PhgTypeKind.UInt32 || k2 = PhgTypeKind.UInt64)) ||
                         ((k1 = PhgTypeKind.UInt32 || k1 = PhgTypeKind.UInt64) && k2 = PhgTypeKind.UInt) then
                        UnifyStatus.Ok
                    elif (k1 = PhgTypeKind.Seq && (k2 = PhgTypeKind.List || k2 = PhgTypeKind.Array)) ||
                         ((k1 = PhgTypeKind.List || k1 = PhgTypeKind.Array) && k2 = PhgTypeKind.Seq) then
                        unifyRec data0.[r1] data0.[r2] (depth + 1)
                    elif k1 = PhgTypeKind.Array && k2 = PhgTypeKind.NamedApp then
                        let p2 = data1.[r2]
                        let s2, n2 = p2 >>> 8, p2 &&& 0xFF
                        if n2 >= 1 then unifyRec data0.[r1] args.[s2] (depth + 1)
                        else UnifyStatus.TypeMismatch
                    elif k2 = PhgTypeKind.Array && k1 = PhgTypeKind.NamedApp then
                        let p1 = data1.[r1]
                        let s1, n1 = p1 >>> 8, p1 &&& 0xFF
                        if n1 >= 1 then unifyRec args.[s1] data0.[r2] (depth + 1)
                        else UnifyStatus.TypeMismatch
                    elif k1 = PhgTypeKind.Measure then
                        // Dimension 0 (dimensionless) unifies with bare numeric; non-zero dimension vs unannotated bare literal allowed for `0`
                        if data1.[r1] = 0 then unifyRec data0.[r1] r2 (depth + 1)
                        elif isNumericKind k2 then unifyRec data0.[r1] r2 (depth + 1)
                        else UnifyStatus.MeasureMismatch
                    elif k2 = PhgTypeKind.Measure then
                        if data1.[r2] = 0 then unifyRec r1 data0.[r2] (depth + 1)
                        elif isNumericKind k1 then unifyRec r1 data0.[r2] (depth + 1)
                        else UnifyStatus.MeasureMismatch
                    else
                        UnifyStatus.TypeMismatch
        unifyRec t1 t2 0

    /// HM + NTU unification over flat Union-Find arrays. Returns true on success, false on type mismatch.
    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member this.Unify(t1: int, t2: int) : bool =
        this.UnifyEx(t1, t2) = UnifyStatus.Ok

    /// Zero-allocation HM scheme instantiation: replaces all TypeVars with `level > genLevel` with fresh vars at `curLevel`.
    member this.Instantiate(ty: int, genLevel: int, curLevel: int) : int =
        let r0 = this.Find(ty)
        if kinds.[r0] < PhgTypeKind.TypeVar then r0 // Primitive: instant O(1) return!
        else
            curStamp <- curStamp + 1
            if curStamp > 1_000_000_000 then
                Array.Clear(instStamp, 0, instStamp.Length)
                curStamp <- 1
            let stamp = curStamp
            let rec copy (t: int) (depth: int) : int =
                if depth > 48 then t
                else
                    let r = this.Find(t)
                    match kinds.[r] with
                    | PhgTypeKind.TypeVar ->
                        if data0.[r] > genLevel then
                            if instStamp.[r] = stamp then instMap.[r]
                            else
                                let fv = this.FreshVar(curLevel)
                                instStamp.[r] <- stamp
                                instMap.[r] <- fv
                                fv
                        else r
                    | PhgTypeKind.Fun ->
                        let a = copy data0.[r] (depth + 1)
                        let b = copy data1.[r] (depth + 1)
                        if a = data0.[r] && b = data1.[r] then r else this.MakeFun(a, b)
                    | PhgTypeKind.Result ->
                        let a = copy data0.[r] (depth + 1)
                        let b = copy data1.[r] (depth + 1)
                        if a = data0.[r] && b = data1.[r] then r else this.MakeResult(a, b)
                    | PhgTypeKind.Map ->
                        let a = copy data0.[r] (depth + 1)
                        let b = copy data1.[r] (depth + 1)
                        if a = data0.[r] && b = data1.[r] then r else this.MakeMap(a, b)
                    | PhgTypeKind.List | PhgTypeKind.Seq | PhgTypeKind.Set | PhgTypeKind.Async | PhgTypeKind.Option
                    | PhgTypeKind.Array | PhgTypeKind.ByRef | PhgTypeKind.NativePtr
                    | PhgTypeKind.CHandle | PhgTypeKind.FnPtr | PhgTypeKind.ReadOnlyView | PhgTypeKind.ExprQuote
                    | PhgTypeKind.View | PhgTypeKind.Arena
                    | PhgTypeKind.Incremental | PhgTypeKind.Signal | PhgTypeKind.Store
                    | PhgTypeKind.JsRef | PhgTypeKind.MbsHandle
                    | PhgTypeKind.Observable | PhgTypeKind.ActorRef | PhgTypeKind.ReplyChannel
                    | PhgTypeKind.Neg | PhgTypeKind.Frac ->
                        let e = copy data0.[r] (depth + 1)
                        if e = data0.[r] then r else this.MakeUnary(kinds.[r], e, data1.[r])
                    | PhgTypeKind.Measure ->
                        let b = copy data0.[r] (depth + 1)
                        if b = data0.[r] then r else this.MakeMeasure(b, data1.[r])
                    | PhgTypeKind.Tuple ->
                        let s, n = data0.[r], data1.[r]
                        let baseSp = instSp
                        if baseSp + n > instScratch.Length then
                            let mutable cap = max (baseSp + n) (instScratch.Length * 2)
                            let next = GC.AllocateUninitializedArray<int> cap
                            Array.Copy(instScratch, 0, next, 0, baseSp)
                            instScratch <- next
                        instSp <- baseSp + n
                        let mutable changed = false
                        for i = 0 to n - 1 do
                            let c = copy args.[s + i] (depth + 1)
                            instScratch.[baseSp + i] <- c
                            if c <> args.[s + i] then changed <- true
                        let res = if not changed then r else this.MakeTuple(ReadOnlySpan<int>(instScratch, baseSp, n))
                        instSp <- baseSp
                        res
                    | PhgTypeKind.NamedApp ->
                        let pack = data1.[r]
                        let s, n = pack >>> 8, pack &&& 0xFF
                        let baseSp = instSp
                        if baseSp + n > instScratch.Length then
                            let mutable cap = max (baseSp + n) (instScratch.Length * 2)
                            let next = GC.AllocateUninitializedArray<int> cap
                            Array.Copy(instScratch, 0, next, 0, baseSp)
                            instScratch <- next
                        instSp <- baseSp + n
                        let mutable changed = false
                        for i = 0 to n - 1 do
                            let c = copy args.[s + i] (depth + 1)
                            instScratch.[baseSp + i] <- c
                            if c <> args.[s + i] then changed <- true
                        let res = if not changed then r else this.MakeNamedApp(data0.[r], ReadOnlySpan<int>(instScratch, baseSp, n))
                        instSp <- baseSp
                        res
                    | _ -> r
            copy r0 0

    /// Materialize a human-readable type string (diagnostics & verification only, never called on hot path).
    member this.FormatType(ty: int) : string =
        let sb = StringBuilder()
        let rec fmt (t: int) (depth: int) =
            if depth > 16 then sb.Append("...") |> ignore
            else
                let r = this.Find(t)
                match kinds.[r] with
                | PhgTypeKind.Unit -> sb.Append("unit") |> ignore
                | PhgTypeKind.Bool -> sb.Append("bool") |> ignore
                | PhgTypeKind.Char -> sb.Append("char") |> ignore
                | PhgTypeKind.String -> sb.Append("string") |> ignore
                | PhgTypeKind.Int8 -> sb.Append("int8") |> ignore
                | PhgTypeKind.UInt8 -> sb.Append("uint8") |> ignore
                | PhgTypeKind.Int16 -> sb.Append("int16") |> ignore
                | PhgTypeKind.UInt16 -> sb.Append("uint16") |> ignore
                | PhgTypeKind.Int32 | PhgTypeKind.Int -> sb.Append("int") |> ignore
                | PhgTypeKind.UInt32 | PhgTypeKind.UInt -> sb.Append("uint32") |> ignore
                | PhgTypeKind.Int64 -> sb.Append("int64") |> ignore
                | PhgTypeKind.UInt64 -> sb.Append("uint64") |> ignore
                | PhgTypeKind.NativeInt -> sb.Append("nativeint") |> ignore
                | PhgTypeKind.UNativeInt -> sb.Append("unativeint") |> ignore
                | PhgTypeKind.Float32 -> sb.Append("float32") |> ignore
                | PhgTypeKind.Float64 -> sb.Append("float") |> ignore
                | PhgTypeKind.Decimal -> sb.Append("decimal") |> ignore
                | PhgTypeKind.Void -> sb.Append("void") |> ignore
                | PhgTypeKind.ByteArray -> sb.Append("byte[]") |> ignore
                | PhgTypeKind.Error -> sb.Append("<error>") |> ignore
                | PhgTypeKind.Unknown -> sb.Append("_") |> ignore
                | PhgTypeKind.TypeVar -> sb.Append($"'t{data1.[r]}") |> ignore
                | PhgTypeKind.Fun ->
                    let a = this.Find(data0.[r])
                    if kinds.[a] = PhgTypeKind.Fun then
                        sb.Append('(') |> ignore; fmt a (depth + 1); sb.Append(')') |> ignore
                    else fmt a (depth + 1)
                    sb.Append(" -> ") |> ignore
                    fmt data1.[r] (depth + 1)
                | PhgTypeKind.Tuple ->
                    sb.Append('(') |> ignore
                    let s, n = data0.[r], data1.[r]
                    for i = 0 to n - 1 do
                        if i > 0 then sb.Append(" * ") |> ignore
                        fmt args.[s + i] (depth + 1)
                    sb.Append(')') |> ignore
                | PhgTypeKind.Array -> fmt data0.[r] (depth + 1); sb.Append("[]") |> ignore
                | PhgTypeKind.List -> fmt data0.[r] (depth + 1); sb.Append(" list") |> ignore
                | PhgTypeKind.Seq -> sb.Append("seq<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Option -> fmt data0.[r] (depth + 1); sb.Append(" option") |> ignore
                | PhgTypeKind.Result ->
                    sb.Append("Result<") |> ignore; fmt data0.[r] (depth + 1); sb.Append(", ") |> ignore
                    fmt data1.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Map ->
                    sb.Append("Map<") |> ignore; fmt data0.[r] (depth + 1); sb.Append(", ") |> ignore
                    fmt data1.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Set -> sb.Append("Set<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Async -> sb.Append("Async<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.CHandle -> sb.Append("CHandle<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.FnPtr -> sb.Append("FnPtr<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.ReadOnlyView -> sb.Append("ReadOnlyView<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.View -> sb.Append("View<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Arena -> sb.Append("Arena<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Multivector -> sb.Append($"Multivector<alg#{data0.[r]}, p#{data1.[r]}>") |> ignore
                | PhgTypeKind.Incremental -> sb.Append("Incremental<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Signal -> sb.Append("Signal<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Effect -> sb.Append("Effect") |> ignore
                | PhgTypeKind.Store -> sb.Append("Store<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Owner -> sb.Append("Owner") |> ignore
                | PhgTypeKind.JsValue -> sb.Append("JsValue") |> ignore
                | PhgTypeKind.JsRef -> sb.Append("JsRef<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.MbsHandle -> sb.Append("Handle<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.CredToken -> sb.Append("CredToken") |> ignore
                | PhgTypeKind.Observable -> sb.Append("Observable<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Subscription -> sb.Append("Subscription") |> ignore
                | PhgTypeKind.ActorRef -> sb.Append("ActorRef<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.ReplyChannel -> sb.Append("ReplyChannel<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Neg -> sb.Append("Neg<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Frac -> sb.Append("Frac<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.ExprQuote -> sb.Append("Expr<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.ByRef -> sb.Append("byref<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.NativePtr -> sb.Append("nativeptr<") |> ignore; fmt data0.[r] (depth + 1); sb.Append('>') |> ignore
                | PhgTypeKind.Record -> sb.Append($"record#{data0.[r]}") |> ignore
                | PhgTypeKind.Union -> sb.Append($"union#{data0.[r]}") |> ignore
                | PhgTypeKind.Enum -> sb.Append($"enum#{data0.[r]}") |> ignore
                | PhgTypeKind.Measure -> fmt data0.[r] (depth + 1); sb.Append($"<dim#{data1.[r]}>") |> ignore
                | PhgTypeKind.NamedApp -> sb.Append($"type#{data0.[r]}<>") |> ignore
                | _ -> sb.Append("?") |> ignore
        fmt ty 0
        sb.ToString()
