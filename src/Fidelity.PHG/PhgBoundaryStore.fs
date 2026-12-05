module Fidelity.PHG.PhgBoundaryStore

open System
open System.Buffers.Binary
open System.Collections.Generic
open System.Runtime.CompilerServices
open System.Text
open Fidelity.PHG.GeneratedBoundaryPlan

/// Flat boundary parameter row aligned 1-to-1 with `theories/FarscapeBoundary.v` (`BoundaryParam`).
[<Struct>]
type PhgBoundaryParam =
    val CarrierTag: byte       // BoundaryCarrierTag.*
    val WidthOrAux: int        // BoundaryWidthTag.* (Sint/Uint/Float), sigId (FnEntry), layoutId (Struct)
    val RoleTag: byte          // BoundaryRoleTag.*
    val AccessTag: byte        // BoundaryAccessTag.* (when RoleTag = ByRef)
    val ExtentTag: byte        // BoundaryExtentTag.*
    val ExtentAux: int         // countParamOrd (CountedByParam) or companionExternId (CompanionFn)
    val NullabilityTag: byte   // BoundaryNullabilityTag.*
    val HypothesisId: int      // index into Hypotheses[] or -1
    val FixedValue: int64      // constant value when RoleTag = FixedConst
    val ClefParamOrd: int      // -1 for FixedConst, else 0..ClefParamCount-1
    new(carrierTag, widthOrAux, roleTag, accessTag, extentTag, extentAux, nullabilityTag, hypothesisId, fixedValue, clefParamOrd) =
        { CarrierTag = carrierTag
          WidthOrAux = widthOrAux
          RoleTag = roleTag
          AccessTag = accessTag
          ExtentTag = extentTag
          ExtentAux = extentAux
          NullabilityTag = nullabilityTag
          HypothesisId = hypothesisId
          FixedValue = fixedValue
          ClefParamOrd = clefParamOrd }

/// Flat foreign extern boundary contract aligned with `FarscapeBoundary.BoundaryExtern`.
[<Struct>]
type PhgBoundaryExtern =
    val BindingNodeG: int
    val Library: string
    val CName: string
    val ParamStart: int
    val ParamCount: int
    val ClefParamCount: int
    val RetCarrierTag: byte
    val RetWidthOrAux: int
    val RetExtentTag: byte
    val RetExtentAux: int          // companionExternId when RetExtentTag = CompanionFn, else -1
    val RetCompanionArgStart: int
    val RetCompanionArgCount: int
    val RetLifetimeTag: byte
    val RetOwnerOrReleaseExt: int  // releaseExternId (OwnedReturn) or ownerParamOrd (BorrowedFrom/RetainedUntil)
    val RetReleaseParamOrd: int    // releaseParamOrd (OwnedReturn)
    val RetNullabilityTag: byte
    val RetHypothesisId: int
    val InvalidatorStart: int
    val InvalidatorCount: int
    new(bindingNodeG, library, cName, paramStart, paramCount, clefParamCount,
        retCarrierTag, retWidthOrAux, retExtentTag, retExtentAux, retCompArgStart, retCompArgCount,
        retLifetimeTag, retOwnerOrRelExt, retRelParamOrd, retNullTag, retHypId, invStart, invCount) =
        { BindingNodeG = bindingNodeG
          Library = library
          CName = cName
          ParamStart = paramStart
          ParamCount = paramCount
          ClefParamCount = clefParamCount
          RetCarrierTag = retCarrierTag
          RetWidthOrAux = retWidthOrAux
          RetExtentTag = retExtentTag
          RetExtentAux = retExtentAux
          RetCompanionArgStart = retCompArgStart
          RetCompanionArgCount = retCompArgCount
          RetLifetimeTag = retLifetimeTag
          RetOwnerOrReleaseExt = retOwnerOrRelExt
          RetReleaseParamOrd = retRelParamOrd
          RetNullabilityTag = retNullTag
          RetHypothesisId = retHypId
          InvalidatorStart = invStart
          InvalidatorCount = invCount }

/// Flat callback entry signature (`FarscapeBoundary.BoundaryCallbackSig`).
[<Struct>]
type PhgBoundaryCallbackSig =
    val ParamStart: int
    val ParamCount: int
    val RetCarrierTag: byte
    val RetWidthOrAux: int
    new(paramStart, paramCount, retCarrierTag, retWidthOrAux) =
        { ParamStart = paramStart
          ParamCount = paramCount
          RetCarrierTag = retCarrierTag
          RetWidthOrAux = retWidthOrAux }

/// Directed `(externId, paramOrd)` reference for invalidators / retirements.
[<Struct>]
type PhgBoundaryEdgeTarget =
    val ExternId: int
    val ParamOrd: int
    new(externId, paramOrd) = { ExternId = externId; ParamOrd = paramOrd }

/// Flat struct field layout specification (`FarscapeBoundary.StructFieldSpec`).
[<Struct>]
type PhgBoundaryField =
    val Name: string
    val Offset: int
    val Size: int
    val Align: int
    val CarrierTag: byte
    val WidthOrAux: int
    val AccessTag: byte
    new(name, offset, size, align, carrierTag, widthOrAux, accessTag) =
        { Name = name
          Offset = offset
          Size = size
          Align = align
          CarrierTag = carrierTag
          WidthOrAux = widthOrAux
          AccessTag = accessTag }

/// Flat struct layout specification (`FarscapeBoundary.StructLayoutSpec`).
[<Struct>]
type PhgBoundaryStruct =
    val Name: string
    val Size: int
    val Align: int
    val IsUnion: bool
    val MayAlias: bool
    val FieldStart: int
    val FieldCount: int
    new(name, size, align, isUnion, mayAlias, fieldStart, fieldCount) =
        { Name = name
          Size = size
          Align = align
          IsUnion = isUnion
          MayAlias = mayAlias
          FieldStart = fieldStart
          FieldCount = fieldCount }

/// Provenance of an external execution hypothesis (never a compiler proof).
[<Struct>]
type PhgBoundaryHypothesis =
    val Identity: string
    val Version: string
    val Source: string
    new(identity, version, source) =
        { Identity = identity; Version = version; Source = source }

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline isIntegerCarrierTag (tag: byte) : bool =
    tag = BoundaryCarrierTag.Sint || tag = BoundaryCarrierTag.Uint

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline widthTagBits (wTag: int) : int =
    if uint wTag < 4u then int abiWidthBitsTable.[wTag] else 0

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline tryWidthTagOfBits (bits: int) : int =
    match bits with
    | 8  -> int BoundaryWidthTag.W8
    | 16 -> int BoundaryWidthTag.W16
    | 32 -> int BoundaryWidthTag.W32
    | 64 -> int BoundaryWidthTag.W64
    | _  -> -1

/// Pooled Struct-of-Arrays store for the closed 5-primitive Farscape boundary calculus inside `Fidelity.PHG`.
/// Zero dependency on `BAREWire`, `Fidelity.PSG`, or `Clef.Compiler.Service`.
[<Sealed>]
type PhgBoundaryStore(?initialCap: int) =
    let initCap = max 16 (defaultArg initialCap 32)
    let externs = ResizeArray<PhgBoundaryExtern>(initCap)
    let paramRows = ResizeArray<PhgBoundaryParam>(initCap * 4)
    let callbacks = ResizeArray<PhgBoundaryCallbackSig>(16)
    let cbParamCarriers = ResizeArray<byte>(64)
    let cbParamAux = ResizeArray<int>(64)
    let companionArgs = ResizeArray<int>(32)
    let invalidators = ResizeArray<PhgBoundaryEdgeTarget>(32)
    let structs = ResizeArray<PhgBoundaryStruct>(16)
    let fields = ResizeArray<PhgBoundaryField>(64)
    let hypotheses = ResizeArray<PhgBoundaryHypothesis>(16)
    let bindingToExtern = Dictionary<int, int>()
    let externByCName = Dictionary<string, int>(StringComparer.Ordinal)

    member _.ExternCount = externs.Count
    member _.ParamCount = paramRows.Count
    member _.CallbackCount = callbacks.Count
    member _.StructCount = structs.Count
    member _.FieldCount = fields.Count
    member _.HypothesisCount = hypotheses.Count

    member _.Externs = externs
    member _.Params = paramRows
    member _.Callbacks = callbacks
    member _.CbParamCarriers = cbParamCarriers
    member _.CbParamAux = cbParamAux
    member _.CompanionArgs = companionArgs
    member _.Invalidators = invalidators
    member _.Structs = structs
    member _.Fields = fields
    member _.Hypotheses = hypotheses

    member _.Reset() =
        externs.Clear()
        paramRows.Clear()
        callbacks.Clear()
        cbParamCarriers.Clear()
        cbParamAux.Clear()
        companionArgs.Clear()
        invalidators.Clear()
        structs.Clear()
        fields.Clear()
        hypotheses.Clear()
        bindingToExtern.Clear()
        externByCName.Clear()

    member _.AddHypothesis(identity: string, version: string, source: string) : int =
        let id = hypotheses.Count
        hypotheses.Add(PhgBoundaryHypothesis(identity, version, source))
        id

    member _.AddCallbackSig(paramCarriers: byte[], paramAux: int[], retCarrierTag: byte, retWidthOrAux: int) : int =
        let pStart = cbParamCarriers.Count
        let n = min paramCarriers.Length paramAux.Length
        for i = 0 to n - 1 do
            cbParamCarriers.Add(paramCarriers.[i])
            cbParamAux.Add(paramAux.[i])
        let id = callbacks.Count
        callbacks.Add(PhgBoundaryCallbackSig(pStart, n, retCarrierTag, retWidthOrAux))
        id

    member _.AddStruct(name: string, size: int, align: int, isUnion: bool, mayAlias: bool, fieldSpecs: PhgBoundaryField[]) : int =
        let fStart = fields.Count
        for i = 0 to fieldSpecs.Length - 1 do
            fields.Add(fieldSpecs.[i])
        let id = structs.Count
        structs.Add(PhgBoundaryStruct(name, size, align, isUnion, mayAlias, fStart, fieldSpecs.Length))
        id

    member _.AddExtern(
        bindingNodeG: int,
        library: string,
        cName: string,
        pRows: PhgBoundaryParam[],
        clefParamCount: int,
        retCarrierTag: byte,
        retWidthOrAux: int,
        retExtentTag: byte,
        retExtentAux: int,
        retCompanionArgOrds: int[],
        retLifetimeTag: byte,
        retOwnerOrRelExt: int,
        retRelParamOrd: int,
        retNullabilityTag: byte,
        retHypothesisId: int,
        invs: PhgBoundaryEdgeTarget[]) : int =
        let pStart = paramRows.Count
        for i = 0 to pRows.Length - 1 do
            paramRows.Add(pRows.[i])
        let caStart = companionArgs.Count
        for i = 0 to retCompanionArgOrds.Length - 1 do
            companionArgs.Add(retCompanionArgOrds.[i])
        let invStart = invalidators.Count
        for i = 0 to invs.Length - 1 do
            invalidators.Add(invs.[i])
        let id = externs.Count
        externs.Add(
            PhgBoundaryExtern(
                bindingNodeG, library, cName, pStart, pRows.Length, clefParamCount,
                retCarrierTag, retWidthOrAux, retExtentTag, retExtentAux, caStart, retCompanionArgOrds.Length,
                retLifetimeTag, retOwnerOrRelExt, retRelParamOrd, retNullabilityTag, retHypothesisId, invStart, invs.Length))
        if bindingNodeG >= 0 then bindingToExtern.[bindingNodeG] <- id
        if not (String.IsNullOrEmpty cName) && not (externByCName.ContainsKey cName) then
            externByCName.[cName] <- id
        id

    /// Update an existing extern's cross-references (used during 2-pass resolution when companion/release/invalidator
    /// externs appear later in the same file).
    member _.SetExternLifetimeAndCompanion(
        extId: int,
        retExtentTag: byte,
        retExtentAux: int,
        retCompanionArgOrds: int[],
        retLifetimeTag: byte,
        retOwnerOrRelExt: int,
        retRelParamOrd: int,
        invs: PhgBoundaryEdgeTarget[]) =
        if extId >= 0 && extId < externs.Count then
            let cur = externs.[extId]
            let caStart = companionArgs.Count
            for i = 0 to retCompanionArgOrds.Length - 1 do companionArgs.Add(retCompanionArgOrds.[i])
            let invStart = invalidators.Count
            for i = 0 to invs.Length - 1 do invalidators.Add(invs.[i])
            externs.[extId] <-
                PhgBoundaryExtern(
                    cur.BindingNodeG, cur.Library, cur.CName, cur.ParamStart, cur.ParamCount, cur.ClefParamCount,
                    cur.RetCarrierTag, cur.RetWidthOrAux, retExtentTag, retExtentAux, caStart, retCompanionArgOrds.Length,
                    retLifetimeTag, retOwnerOrRelExt, retRelParamOrd, cur.RetNullabilityTag, cur.RetHypothesisId, invStart, invs.Length)

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.TryFindByBinding(bindingNodeG: int) : int =
        match bindingToExtern.TryGetValue(bindingNodeG) with
        | true, id -> id
        | false, _ -> -1

    [<MethodImpl(MethodImplOptions.AggressiveInlining)>]
    member _.TryFindByCName(cName: string) : int =
        match externByCName.TryGetValue(cName) with
        | true, id -> id
        | false, _ -> -1

    /// Exact O(E) executable implementation of Rocq `FarscapeBoundary.boundary_store_well_formed`
    /// and `FarscapeBoundary.struct_layout_wf`!
    member _.Validate() : Result<unit, string> =
        let numExts = externs.Count
        let numCbs = callbacks.Count
        let numStructs = structs.Count
        let numHyps = hypotheses.Count

        let checkCarrier (tag: byte) (aux: int) (ctx: string) : Result<unit, string> =
            match tag with
            | BoundaryCarrierTag.Sint | BoundaryCarrierTag.Uint ->
                if uint aux < 4u then Ok ()
                else Error $"CCS8207: Invalid integer ABI width tag {aux} in {ctx}"
            | BoundaryCarrierTag.Float ->
                if aux = int BoundaryWidthTag.W32 || aux = int BoundaryWidthTag.W64 then Ok ()
                else Error $"CCS8207: Invalid float ABI width tag {aux} in {ctx}"
            | BoundaryCarrierTag.OpaqueHandle | BoundaryCarrierTag.Bool | BoundaryCarrierTag.Void -> Ok ()
            | BoundaryCarrierTag.FnEntry ->
                if aux >= 0 && aux < numCbs then Ok ()
                else Error $"CCS8208: Callback entry sigId {aux} out of bounds [0..{numCbs - 1}] in {ctx}"
            | BoundaryCarrierTag.Struct ->
                if aux >= 0 && aux < numStructs then Ok ()
                else Error $"CCS8208: Struct layoutId {aux} out of bounds [0..{numStructs - 1}] in {ctx}"
            | _ -> Error $"CCS8207: Unknown AbiCarrier tag {tag} in {ctx}"

        let checkNull (tag: byte) (hypId: int) (ctx: string) : Result<unit, string> =
            if tag = BoundaryNullabilityTag.NonNull then Ok ()
            elif tag = BoundaryNullabilityTag.Nullable then
                if hypId = -1 || (hypId >= 0 && hypId < numHyps) then Ok ()
                else Error $"CCS8208: Nullable hypothesisId {hypId} out of bounds in {ctx}"
            else Error $"CCS8208: Invalid Nullability tag {tag} in {ctx}"

        let mutable err : string option = None

        // 1. Validate StructLayoutSpec invariants (`struct_layout_wf`)
        let mutable si = 0
        while si < numStructs && err.IsNone do
            let s = structs.[si]
            if s.Align <= 0 then err <- Some $"CCS8207: Struct '{s.Name}' has non-positive align {s.Align}"
            elif s.Size < 0 || s.Size % s.Align <> 0 then err <- Some $"CCS8207: Struct '{s.Name}' size {s.Size} not aligned to {s.Align}"
            else
                let mutable prevEnd = 0
                let mutable fi = 0
                while fi < s.FieldCount && err.IsNone do
                    let fld = fields.[s.FieldStart + fi]
                    if fld.Size <= 0 || fld.Align <= 0 then
                        err <- Some $"CCS8207: Struct '{s.Name}' field '{fld.Name}' has invalid size/align ({fld.Size}/{fld.Align})"
                    elif fld.Offset < 0 || fld.Offset % fld.Align <> 0 then
                        err <- Some $"CCS8207: Struct '{s.Name}' field '{fld.Name}' offset {fld.Offset} not aligned to {fld.Align}"
                    elif fld.Offset + fld.Size > s.Size then
                        err <- Some $"CCS8207: Struct '{s.Name}' field '{fld.Name}' overflows struct size {s.Size}"
                    elif not s.IsUnion && fld.Offset < prevEnd then
                        err <- Some $"CCS8207: Struct '{s.Name}' field '{fld.Name}' overlaps previous field (offset {fld.Offset} < {prevEnd})"
                    else
                        match checkCarrier fld.CarrierTag fld.WidthOrAux $"struct {s.Name}.{fld.Name}" with
                        | Error e -> err <- Some e
                        | Ok () ->
                            if not s.IsUnion then prevEnd <- fld.Offset + fld.Size
                    fi <- fi + 1
            si <- si + 1

        // 2. Validate Callback signatures
        let mutable ci = 0
        while ci < numCbs && err.IsNone do
            let cb = callbacks.[ci]
            let mutable pi = 0
            while pi < cb.ParamCount && err.IsNone do
                match checkCarrier cbParamCarriers.[cb.ParamStart + pi] cbParamAux.[cb.ParamStart + pi] $"callback#{ci}.param{pi}" with
                | Error e -> err <- Some e
                | Ok () -> ()
                pi <- pi + 1
            if err.IsNone then
                match checkCarrier cb.RetCarrierTag cb.RetWidthOrAux $"callback#{ci}.ret" with
                | Error e -> err <- Some e
                | Ok () -> ()
            ci <- ci + 1

        // 3. Validate Externs (`boundary_store_well_formed`)
        let mutable ei = 0
        while ei < numExts && err.IsNone do
            let ex = externs.[ei]
            let ctx = $"extern '{ex.CName}'"
            let mutable nonFixedCnt = 0
            let mutable pi = 0
            while pi < ex.ParamCount && err.IsNone do
                let p = paramRows.[ex.ParamStart + pi]
                if p.RoleTag <> BoundaryRoleTag.FixedConst then nonFixedCnt <- nonFixedCnt + 1
                match checkCarrier p.CarrierTag p.WidthOrAux $"{ctx}.param{pi}" with
                | Error e -> err <- Some e
                | Ok () ->
                    if p.RoleTag > BoundaryRoleTag.FixedConst then
                        err <- Some $"CCS8208: Invalid ParamRole tag {p.RoleTag} in {ctx}.param{pi}"
                    elif p.RoleTag = BoundaryRoleTag.ByRef && p.AccessTag > BoundaryAccessTag.ReadWrite then
                        err <- Some $"CCS8208: Invalid AccessKind tag {p.AccessTag} in {ctx}.param{pi}"
                    elif p.ExtentTag = BoundaryExtentTag.CountedByParam then
                        let k = p.ExtentAux
                        if k < 0 || k >= ex.ParamCount || k = pi then
                            err <- Some $"CCS8208: CountedByParam ordinal {k} invalid for {ctx}.param{pi}"
                        elif not (isIntegerCarrierTag paramRows.[ex.ParamStart + k].CarrierTag) then
                            err <- Some $"CCS8208: CountedByParam slot {k} in {ctx} is not an integer carrier"
                    elif p.ExtentTag = BoundaryExtentTag.CompanionFn then
                        if p.ExtentAux < 0 || p.ExtentAux >= numExts then
                            err <- Some $"CCS8208: CompanionFn externId {p.ExtentAux} out of bounds in {ctx}.param{pi}"
                    if err.IsNone then
                        match checkNull p.NullabilityTag p.HypothesisId $"{ctx}.param{pi}" with
                        | Error e -> err <- Some e
                        | Ok () -> ()
                pi <- pi + 1

            if err.IsNone then
                let unitMatchesZero = nonFixedCnt = 0 && ex.ClefParamCount = 1
                if nonFixedCnt <> ex.ClefParamCount && not unitMatchesZero then
                    err <- Some $"CCS8208: {ctx} expects {nonFixedCnt} non-fixed Clef arg(s), binding has {ex.ClefParamCount}"
            if err.IsNone then
                match checkCarrier ex.RetCarrierTag ex.RetWidthOrAux $"{ctx}.ret" with
                | Error e -> err <- Some e
                | Ok () -> ()
            if err.IsNone then
                match checkNull ex.RetNullabilityTag ex.RetHypothesisId $"{ctx}.ret" with
                | Error e -> err <- Some e
                | Ok () -> ()
            if err.IsNone && ex.RetExtentTag = BoundaryExtentTag.CompanionFn then
                if ex.RetExtentAux < 0 || ex.RetExtentAux >= numExts then
                    err <- Some $"CCS8208: Return CompanionFn externId {ex.RetExtentAux} out of bounds in {ctx}"
                else
                    for k = 0 to ex.RetCompanionArgCount - 1 do
                        let ord = companionArgs.[ex.RetCompanionArgStart + k]
                        if ord < 0 || ord >= ex.ParamCount then
                            err <- Some $"CCS8208: Return CompanionFn arg ordinal {ord} out of bounds in {ctx}"
            if err.IsNone then
                match ex.RetLifetimeTag with
                | BoundaryLifetimeTag.OwnedReturn ->
                    let rf = ex.RetOwnerOrReleaseExt
                    let ro = ex.RetReleaseParamOrd
                    if rf < 0 || rf >= numExts || ro < 0 || ro >= externs.[rf].ParamCount then
                        err <- Some $"CCS8208: OwnedReturn release target ({rf}, {ro}) out of bounds in {ctx}"
                | BoundaryLifetimeTag.BorrowedFrom | BoundaryLifetimeTag.RetainedUntil ->
                    let oo = ex.RetOwnerOrReleaseExt
                    if oo < 0 || oo >= ex.ParamCount then
                        err <- Some $"CCS8208: BorrowedFrom/RetainedUntil owner ordinal {oo} out of bounds in {ctx}"
                    elif paramRows.[ex.ParamStart + oo].CarrierTag <> BoundaryCarrierTag.OpaqueHandle then
                        err <- Some $"CCS8208: BorrowedFrom/RetainedUntil owner slot {oo} in {ctx} must be OpaqueHandle"
                    else
                        for k = 0 to ex.InvalidatorCount - 1 do
                            let inv = invalidators.[ex.InvalidatorStart + k]
                            if inv.ExternId < 0 || inv.ExternId >= numExts || inv.ParamOrd < 0 || inv.ParamOrd >= externs.[inv.ExternId].ParamCount then
                                err <- Some $"CCS8208: Invalidator target ({inv.ExternId}, {inv.ParamOrd}) out of bounds in {ctx}"
                | _ -> ()
            ei <- ei + 1

        match err with
        | Some e -> Error e
        | None -> Ok ()

/// Canonical IETF BARE wire codec (`https://baremessages.org`) for `PhgBoundaryStore`,
/// byte-compatible with `BAREWire.Encoding.Encoder`/`Decoder` and aligned with `FarscapeBoundary.bare_boundary_roundtrip_exact`.
module PhgBoundaryBareCodec =

    let private writeUleb (buf: ResizeArray<byte>) (v0: uint64) =
        let mutable v = v0
        let mutable more = true
        while more do
            let b = byte (v &&& 0x7FUL)
            v <- v >>> 7
            if v <> 0UL then buf.Add(b ||| 0x80uy)
            else buf.Add(b); more <- false

    let private writeZigzag (buf: ResizeArray<byte>) (v: int64) =
        let zz = (uint64 v <<< 1) ^^^ uint64 (v >>> 63)
        writeUleb buf zz

    let private writeStr (buf: ResizeArray<byte>) (s: string) =
        if String.IsNullOrEmpty s then writeUleb buf 0UL
        else
            let bytes = Encoding.UTF8.GetBytes s
            writeUleb buf (uint64 bytes.Length)
            for i = 0 to bytes.Length - 1 do buf.Add(bytes.[i])

    let private writeU32 (buf: ResizeArray<byte>) (v: uint32) =
        buf.Add(byte (v &&& 0xFFu))
        buf.Add(byte ((v >>> 8) &&& 0xFFu))
        buf.Add(byte ((v >>> 16) &&& 0xFFu))
        buf.Add(byte ((v >>> 24) &&& 0xFFu))

    let private tryReadUleb (data: ReadOnlySpan<byte>) (off: byref<int>) (outVal: outref<uint64>) : bool =
        let mutable shift = 0
        let mutable acc = 0UL
        let mutable ok = false
        let mutable doneFlag = false
        while off < data.Length && not doneFlag do
            let b = data.[off]
            off <- off + 1
            acc <- acc ||| (uint64 (b &&& 0x7Fuy) <<< shift)
            if (b &&& 0x80uy) = 0uy then
                ok <- true; doneFlag <- true
            else
                shift <- shift + 7
                if shift >= 64 then doneFlag <- true
        outVal <- acc
        ok

    let private tryReadZigzag (data: ReadOnlySpan<byte>) (off: byref<int>) (outVal: outref<int64>) : bool =
        let mutable u = 0UL
        if tryReadUleb data &off &u then
            outVal <- int64 ((u >>> 1) ^^^ (0UL - (u &&& 1UL)))
            true
        else outVal <- 0L; false

    let private tryReadStr (data: ReadOnlySpan<byte>) (off: byref<int>) (outStr: outref<string>) : bool =
        let mutable len64 = 0UL
        if tryReadUleb data &off &len64 && len64 <= uint64 (data.Length - off) then
            let len = int len64
            outStr <- if len = 0 then "" else Encoding.UTF8.GetString(data.Slice(off, len))
            off <- off + len
            true
        else outStr <- ""; false

    let private tryReadU32 (data: ReadOnlySpan<byte>) (off: byref<int>) (outVal: outref<uint32>) : bool =
        if off + 4 <= data.Length then
            outVal <- BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(off, 4))
            off <- off + 4
            true
        else outVal <- 0u; false

    let encode (store: PhgBoundaryStore) : byte[] =
        let buf = ResizeArray<byte>(256)
        writeU32 buf BoundaryMagicU32
        writeU32 buf BoundaryFormatVersion
        // Hypotheses
        writeUleb buf (uint64 store.HypothesisCount)
        for i = 0 to store.HypothesisCount - 1 do
            let h = store.Hypotheses.[i]
            writeStr buf h.Identity; writeStr buf h.Version; writeStr buf h.Source
        // Structs
        writeUleb buf (uint64 store.StructCount)
        for i = 0 to store.StructCount - 1 do
            let s = store.Structs.[i]
            writeStr buf s.Name
            writeUleb buf (uint64 s.Size); writeUleb buf (uint64 s.Align)
            buf.Add(if s.IsUnion then 1uy else 0uy)
            buf.Add(if s.MayAlias then 1uy else 0uy)
            writeUleb buf (uint64 s.FieldCount)
            for j = 0 to s.FieldCount - 1 do
                let f = store.Fields.[s.FieldStart + j]
                writeStr buf f.Name
                writeUleb buf (uint64 f.Offset); writeUleb buf (uint64 f.Size); writeUleb buf (uint64 f.Align)
                buf.Add(f.CarrierTag); writeZigzag buf (int64 f.WidthOrAux); buf.Add(f.AccessTag)
        // Callbacks
        writeUleb buf (uint64 store.CallbackCount)
        for i = 0 to store.CallbackCount - 1 do
            let c = store.Callbacks.[i]
            writeUleb buf (uint64 c.ParamCount)
            for j = 0 to c.ParamCount - 1 do
                buf.Add(store.CbParamCarriers.[c.ParamStart + j])
                writeZigzag buf (int64 store.CbParamAux.[c.ParamStart + j])
            buf.Add(c.RetCarrierTag); writeZigzag buf (int64 c.RetWidthOrAux)
        // Externs
        writeUleb buf (uint64 store.ExternCount)
        for i = 0 to store.ExternCount - 1 do
            let e = store.Externs.[i]
            writeZigzag buf (int64 e.BindingNodeG)
            writeStr buf e.Library; writeStr buf e.CName
            writeUleb buf (uint64 e.ClefParamCount)
            writeUleb buf (uint64 e.ParamCount)
            for j = 0 to e.ParamCount - 1 do
                let p = store.Params.[e.ParamStart + j]
                buf.Add(p.CarrierTag); writeZigzag buf (int64 p.WidthOrAux)
                buf.Add(p.RoleTag); buf.Add(p.AccessTag)
                buf.Add(p.ExtentTag); writeZigzag buf (int64 p.ExtentAux)
                buf.Add(p.NullabilityTag); writeZigzag buf (int64 p.HypothesisId)
                writeZigzag buf p.FixedValue; writeZigzag buf (int64 p.ClefParamOrd)
            buf.Add(e.RetCarrierTag); writeZigzag buf (int64 e.RetWidthOrAux)
            buf.Add(e.RetExtentTag); writeZigzag buf (int64 e.RetExtentAux)
            writeUleb buf (uint64 e.RetCompanionArgCount)
            for j = 0 to e.RetCompanionArgCount - 1 do
                writeUleb buf (uint64 store.CompanionArgs.[e.RetCompanionArgStart + j])
            buf.Add(e.RetLifetimeTag); writeZigzag buf (int64 e.RetOwnerOrReleaseExt); writeZigzag buf (int64 e.RetReleaseParamOrd)
            buf.Add(e.RetNullabilityTag); writeZigzag buf (int64 e.RetHypothesisId)
            writeUleb buf (uint64 e.InvalidatorCount)
            for j = 0 to e.InvalidatorCount - 1 do
                let inv = store.Invalidators.[e.InvalidatorStart + j]
                writeUleb buf (uint64 inv.ExternId); writeUleb buf (uint64 inv.ParamOrd)
        buf.ToArray()

    let private readByteSpan (data: ReadOnlySpan<byte>) (off: byref<int>) (ok: byref<bool>) : byte =
        if ok && off < data.Length then
            let b = data.[off]
            off <- off + 1
            b
        else
            ok <- false
            0uy

    let private readUlebIntSpan (data: ReadOnlySpan<byte>) (off: byref<int>) (ok: byref<bool>) : int =
        let mutable u = 0UL
        if ok && tryReadUleb data &off &u && u <= uint64 Int32.MaxValue then int u
        else ok <- false; 0

    let private readZigzag64Span (data: ReadOnlySpan<byte>) (off: byref<int>) (ok: byref<bool>) : int64 =
        let mutable z = 0L
        if ok && tryReadZigzag data &off &z then z
        else ok <- false; 0L

    let private readStringSpan (data: ReadOnlySpan<byte>) (off: byref<int>) (ok: byref<bool>) : string =
        let mutable s = ""
        if ok && tryReadStr data &off &s then s
        else ok <- false; ""

    let decodeInto (data: ReadOnlySpan<byte>) (store: PhgBoundaryStore) : Result<unit, string> =
        store.Reset()
        let mutable off = 0
        let mutable magic = 0u
        let mutable ver = 0u
        if not (tryReadU32 data &off &magic) || magic <> BoundaryMagicU32 then
            Error "Invalid BAREWire boundary interchange magic"
        elif not (tryReadU32 data &off &ver) || ver <> BoundaryFormatVersion then
            Error $"Unsupported BARE boundary format version {ver}"
        else
            let mutable ok = true

            // Hypotheses
            let hc = readUlebIntSpan data &off &ok
            for _ = 1 to hc do
                if ok then
                    let id = readStringSpan data &off &ok
                    let v = readStringSpan data &off &ok
                    let src = readStringSpan data &off &ok
                    if ok then store.AddHypothesis(id, v, src) |> ignore
            // Structs
            let sc = readUlebIntSpan data &off &ok
            for _ = 1 to sc do
                if ok then
                    let nm = readStringSpan data &off &ok
                    let sz = readUlebIntSpan data &off &ok
                    let al = readUlebIntSpan data &off &ok
                    let isU = readByteSpan data &off &ok <> 0uy
                    let mayA = readByteSpan data &off &ok <> 0uy
                    let fc = readUlebIntSpan data &off &ok
                    let fArr = if ok && fc <= 4096 then Array.zeroCreate<PhgBoundaryField> fc else ok <- false; Array.empty
                    for j = 0 to fArr.Length - 1 do
                        if ok then
                            let fnm = readStringSpan data &off &ok
                            let foff = readUlebIntSpan data &off &ok
                            let fsz = readUlebIntSpan data &off &ok
                            let fal = readUlebIntSpan data &off &ok
                            let ct = readByteSpan data &off &ok
                            let aux = int (readZigzag64Span data &off &ok)
                            let acc = readByteSpan data &off &ok
                            fArr.[j] <- PhgBoundaryField(fnm, foff, fsz, fal, ct, aux, acc)
                    if ok then store.AddStruct(nm, sz, al, isU, mayA, fArr) |> ignore
            // Callbacks
            let cbc = readUlebIntSpan data &off &ok
            for _ = 1 to cbc do
                if ok then
                    let pc = readUlebIntSpan data &off &ok
                    let pC = if ok && pc <= 256 then Array.zeroCreate<byte> pc else ok <- false; Array.empty
                    let pA = if ok && pc <= 256 then Array.zeroCreate<int> pc else Array.empty
                    for j = 0 to pC.Length - 1 do
                        if ok then
                            pC.[j] <- readByteSpan data &off &ok
                            pA.[j] <- int (readZigzag64Span data &off &ok)
                    let rC = readByteSpan data &off &ok
                    let rA = int (readZigzag64Span data &off &ok)
                    if ok then store.AddCallbackSig(pC, pA, rC, rA) |> ignore
            // Externs
            let ec = readUlebIntSpan data &off &ok
            for _ = 1 to ec do
                if ok then
                    let bNode = int (readZigzag64Span data &off &ok)
                    let lib = readStringSpan data &off &ok
                    let cname = readStringSpan data &off &ok
                    let clefCnt = readUlebIntSpan data &off &ok
                    let pCnt = readUlebIntSpan data &off &ok
                    let pArr = if ok && pCnt <= 256 then Array.zeroCreate<PhgBoundaryParam> pCnt else ok <- false; Array.empty
                    for j = 0 to pArr.Length - 1 do
                        if ok then
                            let ct = readByteSpan data &off &ok
                            let aux = int (readZigzag64Span data &off &ok)
                            let rt = readByteSpan data &off &ok
                            let at = readByteSpan data &off &ok
                            let et = readByteSpan data &off &ok
                            let ea = int (readZigzag64Span data &off &ok)
                            let nt = readByteSpan data &off &ok
                            let hi = int (readZigzag64Span data &off &ok)
                            let fv = readZigzag64Span data &off &ok
                            let co = int (readZigzag64Span data &off &ok)
                            pArr.[j] <- PhgBoundaryParam(ct, aux, rt, at, et, ea, nt, hi, fv, co)
                    let rC = readByteSpan data &off &ok
                    let rA = int (readZigzag64Span data &off &ok)
                    let rEt = readByteSpan data &off &ok
                    let rEa = int (readZigzag64Span data &off &ok)
                    let caCnt = readUlebIntSpan data &off &ok
                    let caArr = if ok && caCnt <= 64 then Array.zeroCreate<int> caCnt else ok <- false; Array.empty
                    for j = 0 to caArr.Length - 1 do
                        if ok then caArr.[j] <- readUlebIntSpan data &off &ok
                    let rLt = readByteSpan data &off &ok
                    let rOw = int (readZigzag64Span data &off &ok)
                    let rRo = int (readZigzag64Span data &off &ok)
                    let rNt = readByteSpan data &off &ok
                    let rHi = int (readZigzag64Span data &off &ok)
                    let invCnt = readUlebIntSpan data &off &ok
                    let invArr = if ok && invCnt <= 256 then Array.zeroCreate<PhgBoundaryEdgeTarget> invCnt else ok <- false; Array.empty
                    for j = 0 to invArr.Length - 1 do
                        if ok then
                            let ie = readUlebIntSpan data &off &ok
                            let ip = readUlebIntSpan data &off &ok
                            invArr.[j] <- PhgBoundaryEdgeTarget(ie, ip)
                    if ok then
                        store.AddExtern(bNode, lib, cname, pArr, clefCnt, rC, rA, rEt, rEa, caArr, rLt, rOw, rRo, rNt, rHi, invArr) |> ignore

            if not ok then Error "Truncated or malformed BARE boundary payload"
            elif off <> data.Length then Error $"Trailing bytes in BARE boundary payload ({data.Length - off} extra byte(s))"
            else store.Validate()
