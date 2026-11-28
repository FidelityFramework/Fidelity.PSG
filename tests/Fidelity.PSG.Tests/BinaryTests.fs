module Fidelity.PSG.Tests.BinaryTests

open System
open System.IO
open Xunit
open Fidelity.PSG

let limits : Binary.Limits =
    { MaxBytes = 4 * 1024 * 1024; MaxCollectionLength = 10000; MaxDepth = 128
      MaxStringBytes = 1024 * 1024; MaxBigIntegerBytes = 4096; MaxValues = 1000000 }

let take = function
    | Result.Ok value -> value
    | Result.Error error -> failwithf "Unexpected binary refusal: %A" error

let private writeState bounds : BinaryRuntime.WriteState =
    { Data = None; Offset = 0; Depth = 0; Remaining = bounds.MaxValues; Limits = bounds }

let private readState bounds bytes : BinaryRuntime.ReadState =
    { Data = bytes; Offset = 0; Depth = 0; Remaining = bounds.MaxValues; Limits = bounds }

let private encoded (writer: BinaryRuntime.WriteState -> 'a -> Result<BinaryRuntime.WriteState, BinaryError>) value =
    let initial = writeState limits
    let measured = writer initial value |> take
    let bytes = Array.zeroCreate measured.Offset
    let written = writer { initial with Data = Some bytes } value |> take
    Assert.Equal(bytes.Length, written.Offset)
    bytes

let private decoded (reader: BinaryRuntime.ReadState -> Result<'a * BinaryRuntime.ReadState, BinaryError>) bytes =
    let value, state = reader (readState limits bytes) |> take
    Assert.Equal(bytes.Length, state.Offset)
    Assert.Equal(0, state.Depth)
    value

let private indexedEncoded (writer: BinaryIndexed.WriteState -> 'a -> Result<BinaryIndexed.WriteState, BinaryError>) value =
    let plan = writer (BinaryIndexed.initialWrite limits) value |> take
    let fragment = BinaryIndexed.fragment plan |> take
    let bytes = Array.zeroCreate (BinaryIndexed.size fragment)
    BinaryIndexed.writeFragment bytes 0 fragment
    bytes

let private indexedReadState bounds bytes =
    BinaryIndexed.initialRead bounds (BAREWire.Memory.ByteSource.ofArray bytes) { Offset = 0UL; Length = uint64 bytes.Length }

[<Fact>]
let ``closed callback binary retains receiving hypothesis and complete original entry incidence`` () =
    let signature : NativeEntrySignature =
        {Parameters = [BoundaryScalar.Integer(64,true)]; Result = Some(BoundaryScalar.Integer(64,true)); CallingConvention = "CDecl"}
    let invocation : BoundaryCallbackInvocation =
        {Identity = NodeId 40; Import = NodeId 41; Parameter = 3; Formal = NodeId 42; Scope = NodeId 43; Signature = signature
         Extent = BoundaryCallbackExtent.DuringCall
         Contract = {Binding = "Foreign.call"; Parameter = 3
                     Signature = {Parameters = [|{Name = "unused"; Type = BAREWire.Descriptors.TypeRef.Integer(BAREWire.Descriptors.Signedness.Signed,64); PassBy = BAREWire.Descriptors.PassBy.Value}|]
                                  ReturnType = BAREWire.Descriptors.TypeRef.Integer(BAREWire.Descriptors.Signedness.Signed,64); CallingConvention = BAREWire.Descriptors.CallConv.CDecl}
                     Hypothesis = {Identity = "foreign-demand"; Version = "7"; Source = "explicit-fixture"}; Scope = "Foreign.scope"}
         Participants = Set.ofList [NodeId 40; NodeId 41; NodeId 42; NodeId 43]}
    let entry : BoundaryClosedEntry =
        {Formation = NodeId 50; Operand = NodeId 51; Declaration = NodeId 52; Implementation = NodeId 53
         Formals = [NodeId 54]; Body = NodeId 55; Lifetime = {Module = NodeId 56; Binding = NodeId 52; Implementation = NodeId 53}
         Invocation = invocation.Identity; ParameterAdaptations = [None]; ResultAdaptation = Some {Consumer = NodeId 55; Operand = NodeId 55; From = 8; To = 64; Adapt = MeetKind.ExtendUnsigned}
         Registrations = Map.empty
         Transport = Set.ofList [NodeId 50; NodeId 51]; Participants = Set.ofList [NodeId 50; NodeId 51; NodeId 52; NodeId 53; NodeId 54; NodeId 55; NodeId 56; NodeId 40]}
    let bytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryCallbackInvocation invocation
    let actual, state = BinaryGenerated.read_Fidelity_PSG_BoundaryCallbackInvocation (indexedReadState limits bytes) |> take
    Assert.Equal(invocation, actual)
    Assert.Equal(0,state.Depth)
    let bytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryClosedEntry entry
    let actual, state = BinaryGenerated.read_Fidelity_PSG_BoundaryClosedEntry (indexedReadState limits bytes) |> take
    Assert.Equal(entry, actual)
    Assert.Equal(0,state.Depth)
    let carrier = BoundaryScalar.Entry invocation.Identity
    let bytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryScalar carrier
    Assert.Equal(carrier, BinaryGenerated.read_Fidelity_PSG_BoundaryScalar (indexedReadState limits bytes) |> take |> fst)

[<Theory>]
[<InlineData(false, false)>]
[<InlineData(true, false)>]
[<InlineData(false, true)>]
[<InlineData(true, true)>]
let ``optional entry binary retains exact absent and present source selection`` present conditional =
    let selected : BoundaryOptionalEntry =
        {Construction = NodeId 60; CaseOrdinal = if present then 1 else 0
         Payload = if present then Some(NodeId 61) else None
         Formation = if present then Some(NodeId 62) else None
         Transport = Set.ofList [NodeId 60; NodeId 63]
         Obligation = NodeId 64}
    let choice =
        if conditional then
            let other = {selected with Construction = NodeId 66; CaseOrdinal = (if present then 0 else 1);
                                       Payload = (if present then None else Some(NodeId 67));
                                       Formation = (if present then None else Some(NodeId 68));
                                       Obligation = NodeId 69}
            BoundaryOptionalEntryChoice.Conditional(NodeId 65, NodeId 70, selected, other)
        else BoundaryOptionalEntryChoice.Direct selected
    let operand : BoundaryOperand =
        {Actual = NodeId 63; Formal = NodeId 42; Abi = BoundaryScalar.Entry(NodeId 40)
         Adaptation = None; OptionalEntry = Some choice; BufferAbsence = None}
    let bytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryOperand operand
    let actual, state = BinaryGenerated.read_Fidelity_PSG_BoundaryOperand (indexedReadState limits bytes) |> take
    Assert.Equal(operand, actual)
    Assert.Equal(0, state.Depth)

[<Fact>]
let ``Pending binary retains reason order duplicates and Unicode without a solver body`` () =
    let expected = ObligationBody.Pending ["Selected target conversion remains Pending."; "λ nullable premise"; "λ nullable premise"]
    let bytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_ObligationBody expected
    let actual, state = BinaryGenerated.read_Fidelity_PSG_ObligationBody (indexedReadState limits bytes) |> take
    Assert.Equal(expected, actual)
    Assert.Equal(0, state.Depth)

[<Fact>]
let ``absence conversion binary retains exact promise content and source plan`` () =
  let roles = [CallbackAbsenceInputRole.Binding; CallbackAbsenceInputRole.Parameter; CallbackAbsenceInputRole.Hypothesis
               CallbackAbsenceInputRole.HypothesisIdentity; CallbackAbsenceInputRole.HypothesisVersion; CallbackAbsenceInputRole.HypothesisSource]
  let account : BoundaryCallbackAbsence =
    { Quote = NodeId 70; DescriptorBinding = NodeId 71; Record = NodeId 72; Import = NodeId 73
      Parameter = 2; Formal = NodeId 74; Invocation = NodeId 75
      Contract = {Binding = "Foreign.receive"; Parameter = 2
                  Hypothesis = {Identity = "foreign.absence"; Version = "v2"; Source = "fixture-λ.pilot.toml"}}
      SourcePath = [NodeId 71; NodeId 70; NodeId 72]
      Inputs = roles |> List.mapi (fun index role -> role, [NodeId(80 + index); NodeId(90 + index)])
      DeclarationFacts = Map.ofList [NodeId 72,
        {Form = "record"; Text = ["current"; "λ"]; Numbers = [-1I; 2I]; References = [NodeId 73]
         Children = [NodeId 80; NodeId 81]; Parent = Some(NodeId 70); SourceType = Build.unitType}] }
  let model : OptionalEntryAbsenceArgumentConversionModel =
    { Call = NodeId 100; Parameter = 2; Actual = NodeId 101; Construction = NodeId 102; SourceCase = 0; Absence = account.Quote; ResultRetirement = None
      Arms = [{CaseOrdinal = 0; Choice = OptionalEntryAbsencePlanChoice.AbsentEntry}
              {CaseOrdinal = 1; Choice = OptionalEntryAbsencePlanChoice.RequiresClosedEntry}] }
  let body = ObligationBody.OptionalEntryAbsenceArgumentConversion model
  let bodyBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_ObligationBody body
  let decodedBody, bodyState = BinaryGenerated.read_Fidelity_PSG_ObligationBody (indexedReadState limits bodyBytes) |> take
  Assert.Equal(body, decodedBody)
  Assert.Equal(0, bodyState.Depth)
  let projection = {Empty.boundary with CallbackAbsences = Map.ofList [account.Quote, account]}
  let bytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryEmissionProjection projection
  let actual, state = BinaryGenerated.read_Fidelity_PSG_BoundaryEmissionProjection (indexedReadState limits bytes) |> take
  Assert.Equal(projection, actual)
  Assert.Equal(0, state.Depth)
  let edge = EdgeRole.BoundaryCallbackAbsence account
  let bytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_EdgeRole edge
  let actual, state = BinaryGenerated.read_Fidelity_PSG_EdgeRole (indexedReadState limits bytes) |> take
  Assert.Equal(edge, actual)
  Assert.Equal(0, state.Depth)

[<Fact>]
let ``absence promise binary refuses a record missing its current content field`` () =
  let contract : BAREWire.Descriptors.CallbackAbsenceContract =
    {Binding = "Foreign.receive"; Parameter = 0; Hypothesis = {Identity = "absence"; Version = "1"; Source = "fixture"}}
  let bytes = indexedEncoded BinaryGenerated.write_BAREWire_Descriptors_CallbackAbsenceContract contract
  // The record frame must retain all three declared fields, including provenance.
  BAREWire.Encoding.Encoder.writeU64 bytes 0 2UL |> ignore
  match BinaryGenerated.read_BAREWire_Descriptors_CallbackAbsenceContract (indexedReadState limits bytes) with
  | Result.Error(BinaryError.Malformed(offset, reason)) ->
    Assert.Equal(0, offset)
    Assert.Equal("Directory arity disagrees with its schema", reason)
  | other -> failwithf "Expected exact absence record field-count refusal, got %A" other

[<Fact>]
let ``Pending binary refuses a ledger claim detached from its optional operand owner`` () =
    let claim : ObligationInfo =
        {Id = "optional-conversion-1"; Kind = "foreign-optional-entry-conversion-0"; Logic = ""
         Statement = "The exact source Option selection requires an admitted target boundary conversion."
         Source = "contract-test.clef:1:1"; Refs = []
         Body = ObligationBody.Pending ["Selected-target optional-entry conversion remains Pending."]}
    let sourceGroups = [[NodeId 1; NodeId 2]; [NodeId 2]]
    let expected =
        {Build.bindingWithLiteral with
            Obligations = [claim]; CurrentClaims = Map.ofList [NodeId 90, claim]
            ObligationSources = Map.ofList [NodeId 90, sourceGroups]}
    match Binary.encode limits expected with
    | Result.Error(BinaryError.InvalidRevision violations) ->
        let violation = Assert.Single violations
        Assert.Equal("CurrentClaims.Pending.Owner", violation.Part)
        Assert.Equal(Some(NodeId 90), violation.Node)
        Assert.Equal("A Pending claim requires exactly one current optional-entry operand account.", violation.Reason)
    | other -> failwithf "Expected exact Pending ownership refusal, got %A" other

[<Fact>]
let ``ordinary omission origins retain their kind ordinal and identities in the binary contract`` () =
  let omissions : OrdinaryOmission list =
    [ {Site = NodeId 5; Origin = OrdinaryOmissionOrigin.CallArgument 0; Actual = NodeId 3}
      {Site = NodeId 5; Origin = OrdinaryOmissionOrigin.CallArgument 7; Actual = NodeId 3}
      {Site = NodeId 5; Origin = OrdinaryOmissionOrigin.BindingInitializer; Actual = NodeId 3} ]
  let images = omissions |> List.map (indexedEncoded BinaryGenerated.write_Fidelity_PSG_OrdinaryOmission)
  Assert.Equal(3, images |> List.distinct |> List.length)
  List.iter2 (fun expected bytes ->
    let actual, state = BinaryGenerated.read_Fidelity_PSG_OrdinaryOmission (indexedReadState limits bytes) |> take
    Assert.Equal(0, state.Depth)
    Assert.Equal(expected, actual)) omissions images

[<Fact>]
let ``initializer omission participant roles retain their distinct binary identities`` () =
  let roles = [ParticipantRole.OmissionSite; ParticipantRole.OmittedActual; ParticipantRole.OmissionBinding; ParticipantRole.OmittedInitializer]
  let images = roles |> List.map (indexedEncoded BinaryGenerated.write_Fidelity_PSG_ParticipantRole)
  Assert.Equal(4, images |> List.distinct |> List.length)
  List.iter2 (fun expected bytes ->
    Assert.Equal(expected, BinaryGenerated.read_Fidelity_PSG_ParticipantRole (indexedReadState limits bytes) |> take |> fst)) roles images

let child (bytes: byte array) (at: int) (index: int) =
    let offset, _ = BAREWire.Encoding.Decoder.readU64 bytes (at + 8 + index * 16)
    int offset

let private malformed = function
    | Result.Error (BinaryError.Malformed _) -> ()
    | value -> failwithf "Expected malformed input refusal, got %A" value

let private exceeded name = function
    | Result.Error (BinaryError.LimitExceeded(actual, _)) -> Assert.Equal(name, actual)
    | value -> failwithf "Expected %s refusal, got %A" name value

[<Fact>]
let ``binary generator output agrees with every reachable compiled contract field`` () =
    let produced = PsgBinaryGeneration.generate typeof<Revision>.Assembly.Location
    let repository = Path.GetFullPath(Path.Combine(__SOURCE_DIRECTORY__, "..", ".."))
    let held = File.ReadAllText(Path.Combine(repository, "src", "Fidelity.PSG", "BinaryGenerated.fs"))
    Assert.True((held = produced), "BinaryGenerated.fs drifted from the compiled contract. Regenerate the complete codec; do not hand-edit cases.")

[<Fact>]
let ``snapshot header has independent version schema and fingerprint bytes`` () =
    let bytes = Binary.encode limits (Revision.empty "g") |> take
    // Pin the approved schema/shape pair independently of the generated values.
    // A changed published shape must earn a deliberate schema migration; merely
    // regenerating the codecs cannot update this oracle.
    let prefix = Convert.FromHexString("4650534749445832020000003E0000005E7CE357695C4B53E50C93E506A76AEB0C96C1C5FA20114661674C3BE0796CAD")
    Assert.Equal<byte>(prefix, bytes[..47])
    Assert.Equal(Revision.Schema, System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(bytes.AsSpan(12, 4)))
    Assert.Equal<byte>(Convert.FromHexString(BinaryGenerated.Fingerprint), bytes[16..47])
    Assert.Equal<byte>([|64uy;0uy;0uy;0uy;0uy;0uy;0uy;0uy|], bytes[48..55])
    let header = child bytes 64 0
    let schema = child bytes header 0
    let producer = child bytes header 1
    Assert.Equal(Revision.Schema, System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(bytes.AsSpan(schema, 4)))
    Assert.Equal<byte>([|1uy;byte 'g'|], bytes[producer..producer + 1])
    let copy = Binary.decode limits bytes |> take
    Assert.Equal(Revision.Schema, copy.Header.Schema)
    Assert.Equal("g", copy.Header.Producer)

[<Fact>]
let ``complete populated snapshot preserves identity ranges relations and literal bits`` () =
    let nan = BitConverter.Int64BitsToDouble(0x7FF8000000000042L)
    let negativeZero = BitConverter.Int64BitsToDouble(Int64.MinValue)
    let literals =
        [ NativeLiteral.Int(Int64.MinValue, NTUKind.NTUint(NTUWidth.Fixed 64))
          NativeLiteral.UInt(UInt64.MaxValue, NTUKind.NTUuint(NTUWidth.Fixed 64))
          NativeLiteral.Float(nan, NTUKind.NTUfloat(NTUWidth.Fixed 64))
          NativeLiteral.Float(negativeZero, NTUKind.NTUfloat(NTUWidth.Fixed 64))
          NativeLiteral.Decimal(Decimal(1234500, 0, 0, true, 4uy))
          NativeLiteral.String "λ\u0000😀"
          NativeLiteral.ByteArray [|0uy;127uy;255uy|]
          NativeLiteral.UInt16Array [|0us;65535us|] ]
    let wide = bigint.One <<< 300
    let nodes = literals |> List.mapi (fun index literal ->
        { Build.node (index + 1) (SemanticKind.Literal literal) [] with
            ValueRange = Some(ValueRange.Bounded(-wide, wide + 7I)) })
    let basis = Build.revision nodes
    let original =
        { basis with
            Platform = { Register = Result.Ok 64; Pointer = Result.Ok 64 }
            DeclarationRoots = [NodeId 1, DeclRoot.EntryPoint]
            Edges = [{ Class = EdgeClass.Range; Role = EdgeRole.SequencePullComposition(23, wide)
                       Ordinal = 9; Sources = [NodeId 2; NodeId 1]; Target = NodeId 3 }]
            Codata = { basis.Codata with SequenceOrigins = Map.ofList [NodeId 2, NodeId 1] }
            Emission = { basis.Emission with Boundary = { basis.Emission.Boundary with Links = Set.ofList ["m"; "c"] } } }
    Assert.Empty(Integrity.check original)
    let bytes = Binary.encode limits original |> take
    let copy = Binary.decode limits bytes |> take
    Assert.Equal<byte>(bytes, Binary.encode limits copy |> take)
    Assert.Equal<NodeId list>(original.Nodes |> Map.keys |> Seq.toList, copy.Nodes |> Map.keys |> Seq.toList)
    Assert.Equal<Hyperedge list>(original.Edges, copy.Edges)
    Assert.Equal(original.Codata, copy.Codata)
    Assert.Equal(original.Emission, copy.Emission)
    Assert.Equal<(NodeId * DeclRoot) list>(original.DeclarationRoots, copy.DeclarationRoots)
    for KeyValue(id, node) in original.Nodes do
        Assert.Equal(node.ValueRange, copy.Nodes[id].ValueRange)
    match copy.Nodes[NodeId 3].Kind, copy.Nodes[NodeId 4].Kind, copy.Nodes[NodeId 5].Kind with
    | SemanticKind.Literal(NativeLiteral.Float(a, _)), SemanticKind.Literal(NativeLiteral.Float(b, _)), SemanticKind.Literal(NativeLiteral.Decimal(c)) ->
        Assert.Equal(0x7FF8000000000042L, BitConverter.DoubleToInt64Bits a)
        Assert.Equal(Int64.MinValue, BitConverter.DoubleToInt64Bits b)
        Assert.Equal<int>(Decimal.GetBits(Decimal(1234500, 0, 0, true, 4uy)), Decimal.GetBits c)
    | _ -> failwith "Literal cases changed during transport"

[<Fact>]
let ``declaration root tags retain LibraryExport distinctly from executable roots`` () =
    for root, tag in [DeclRoot.EntryPoint, 0uy; DeclRoot.HardwareModule, 1uy; DeclRoot.KernelModule, 2uy; DeclRoot.LibraryExport, 3uy] do
        let bytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_DeclRoot root
        Assert.Equal(tag, bytes[child bytes 0 0])
        let copy, state = BinaryGenerated.read_Fidelity_PSG_DeclRoot (indexedReadState limits bytes) |> take
        Assert.Equal(root, copy)
        Assert.Equal(0, state.Depth)
    let unknown = indexedEncoded BinaryGenerated.write_Fidelity_PSG_DeclRoot DeclRoot.LibraryExport
    unknown[child unknown 0 0] <- 4uy
    match BinaryGenerated.read_Fidelity_PSG_DeclRoot (indexedReadState limits unknown) with
    | Result.Error(BinaryError.Malformed(_, "Unknown Fidelity.PSG.DeclRoot case")) -> ()
    | other -> failwithf "Expected exact unknown declaration-root refusal, got %A" other

[<Fact>]
let ``sentinel clause relevance collects exact declared variable names`` () =
    let observation = 3, 11, 4, 10, 0x41uy
    let _, _, clauses = ObligationBody.sentinelTerms "anchor" observation
    let missing = ObligationBody.sentinelMissingVariables "anchor" observation
    Assert.Empty(missing clauses)
    Assert.Equal<string list>(["anchor_byte"], missing (List.take 2 clauses))
    Assert.Equal<string list>(["anchor_entry"; "anchor_offset"], missing ["(= anchor_byte anchor_byte)"])
    Assert.Equal<string list>(["anchor_byte"], missing (List.take 2 clauses @ ["(= anchor_byte_shadow #x00)"]))

[<Fact>]
let ``sentinel transport preserves materialized entry and byte position and the omission disposition`` () =
    let legacy = ObligationBody.NulSentinel 0
    let current = ObligationBody.MaterializedNulSentinel(3, 11, 4, 10, 0x41uy)
    let fields = ObligationBody.sentinelFields "s" (3, 11, 4, 10, 0x41uy)
    Assert.Equal<(string * int * int64 * int64) list>(
        ["s_entry", 32, 4L, 3L; "s_offset", 32, 10L, 11L; "s_byte", 8, 65L, 0L], fields)
    let omitted = ObligationBody.OmittedNulSentinel
    let encode = indexedEncoded BinaryGenerated.write_Fidelity_PSG_ObligationBody
    let decode bytes = BinaryGenerated.read_Fidelity_PSG_ObligationBody (indexedReadState limits bytes)
    for expected, tag in [legacy, 16uy; current, 42uy; omitted, 43uy] do
        let bytes = encode expected
        Assert.Equal(tag, bytes[child bytes 0 0])
        let actual, state = decode bytes |> take
        Assert.Equal(expected, actual)
        Assert.Equal(0, state.Depth)
    let unknown = encode current
    unknown[child unknown 0 0] <- 44uy
    match decode unknown with
    | Result.Error(BinaryError.Malformed(_, "Unknown Fidelity.PSG.ObligationBody case")) -> ()
    | other -> failwithf "Expected exact unknown obligation-body refusal, got %A" other

[<Fact>]
let ``library export binding and root tables retain their distinct flavor in a revision`` () =
    let basis = Build.bindingWithLiteral
    let binding = {basis.Nodes[NodeId 1] with Kind = SemanticKind.Binding("value", false, false, Some DeclRoot.LibraryExport)}
    let classification : ModuleClassification =
        { Name = "Library"; ModuleInit = []; Definitions = [NodeId 1]
          DeclarationRoot = Some(NodeId 1, DeclRoot.LibraryExport) }
    let original =
        {basis with
            Nodes = basis.Nodes.Add(NodeId 1, binding)
            DeclarationRoots = [NodeId 1, DeclRoot.LibraryExport]
            ModuleClassifications = Map.ofList [NodeId 1, classification]}
    Assert.Empty(Integrity.check original)
    let copy = Binary.encode limits original |> take |> Binary.decode limits |> take
    Assert.Equal(binding.Kind, copy.Nodes[NodeId 1].Kind)
    Assert.Equal<(NodeId * DeclRoot) list>(original.DeclarationRoots, copy.DeclarationRoots)
    Assert.Equal<Map<NodeId, ModuleClassification>>(original.ModuleClassifications, copy.ModuleClassifications)
    // This is a transport record control; no lambda or invocation is inferred.
    let roots = {basis.Codata with DeclarationRootLambdas = Map.ofList [NodeId 17, DeclRoot.LibraryExport]}
    let rootBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_Codata roots
    let rootCopy, _ = BinaryGenerated.read_Fidelity_PSG_Codata (indexedReadState limits rootBytes) |> take
    Assert.Equal<Map<NodeId, DeclRoot>>(roots.DeclarationRootLambdas, rootCopy.DeclarationRootLambdas)

[<Fact>]
let ``all proper truncations and trailing bytes are refused`` () =
    let bytes = Binary.encode limits Build.bindingWithLiteral |> take
    for length in 0 .. bytes.Length - 1 do
        Assert.True(Binary.decode limits bytes[..length - 1] |> Result.isError, sprintf "Accepted truncation at %d" length)
    Binary.decode limits (Array.append bytes [|0uy|]) |> malformed

[<Fact>]
let ``unknown format schema digest and union cases fail closed`` () =
    let bytes = Binary.encode limits (Revision.empty "g") |> take
    let mutate at value = let copy = Array.copy bytes in copy[at] <- value; copy
    match Binary.decode limits (mutate 8 3uy) with
    | Result.Error(BinaryError.UnsupportedFormat 3u) -> () | other -> failwithf "%A" other
    // Binary_Images.md: "A schema, format or fingerprint mismatch is refused."
    // Change only the schema; preserve format and digest to isolate refusal.
    let precedingSchema = Revision.Schema - 1
    let incompatibleSchema = Array.copy bytes
    System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(incompatibleSchema.AsSpan(12, 4), precedingSchema)
    match Binary.decode limits incompatibleSchema with
    | Result.Error(BinaryError.SchemaMismatch(expected, actual)) ->
        Assert.Equal(Revision.Schema, expected)
        Assert.Equal(precedingSchema, actual)
    | other -> failwithf "%A" other
    match Binary.decode limits (mutate 16 (bytes[16] ^^^ 0xFFuy)) with
    | Result.Error BinaryError.ContractMismatch -> () | other -> failwithf "%A" other
    let unknown = indexedEncoded BinaryGenerated.write_Fidelity_PSG_NativeLiteral NativeLiteral.Unit
    unknown[child unknown 0 0] <- 127uy
    BinaryGenerated.read_Fidelity_PSG_NativeLiteral (indexedReadState limits unknown) |> malformed

[<Fact>]
let ``structural inconsistencies fail encoding and decoding without repair`` () =
    let foreign = { Build.bindingWithLiteral with Nodes = Build.bindingWithLiteral.Nodes.Remove(NodeId 2) }
    match Binary.encode limits foreign with
    | Result.Error(BinaryError.InvalidRevision failures) -> Assert.NotEmpty failures
    | other -> failwithf "%A" other
    // Corrupt only the referenced child identity in a previously valid image.
    let bytes = Binary.encode limits Build.bindingWithLiteral |> take
    let nodes = child bytes 64 1
    let entry = child bytes nodes 1
    let node = child bytes entry 1
    let children = child bytes node 4
    let childId = child bytes children 1
    let childValue = child bytes childId 1
    BAREWire.Encoding.Encoder.writeI32 bytes childValue 999 |> ignore
    match Binary.decode limits bytes with
    | Result.Error(BinaryError.InvalidRevision failures) -> Assert.NotEmpty failures
    | other -> failwithf "%A" other

[<Fact>]
let ``null graph and byte input are typed refusals`` () =
    Binary.encode limits Unchecked.defaultof<Revision> |> malformed
    Binary.decode limits null |> malformed
    BinaryRuntime.writeArray BinaryRuntime.writeU8 (writeState limits) null |> malformed

[<Fact>]
let ``each public resource limit is enforced before acceptance`` () =
    let revision = Build.bindingWithLiteral
    let bytes = Binary.encode limits revision |> take
    let byteLimit = { limits with MaxBytes = bytes.Length - 1; MaxStringBytes = 100; MaxBigIntegerBytes = 100 }
    Binary.encode byteLimit revision |> exceeded "MaxBytes"
    Binary.decode byteLimit bytes |> exceeded "MaxBytes"
    for name, bounds in
        [ "MaxCollectionLength", { limits with MaxCollectionLength = 0 }
          "MaxDepth", { limits with MaxDepth = 1 }
          "MaxStringBytes", { limits with MaxStringBytes = 0 }
          "MaxValues", { limits with MaxValues = 1 } ] do
        Binary.encode bounds revision |> exceeded name
        Binary.decode bounds bytes |> exceeded name
    BinaryRuntime.writeBigInteger (writeState { limits with MaxBigIntegerBytes = 0 }) 1I |> exceeded "MaxBigIntegerBytes"
    BinaryRuntime.readBigInteger (readState { limits with MaxBigIntegerBytes = 0 } [|1uy;1uy;1uy|]) |> exceeded "MaxBigIntegerBytes"

[<Fact>]
let ``invalid limits refuse even an empty graph`` () =
    let invalid =
        [ {limits with MaxBytes = 0}; {limits with MaxBytes = Int32.MaxValue}
          {limits with MaxCollectionLength = -1}; {limits with MaxDepth = 0}; {limits with MaxDepth = 257}
          {limits with MaxStringBytes = -1}; {limits with MaxBigIntegerBytes = -1}; {limits with MaxValues = 0} ]
    for bounds in invalid do
        match Binary.encode bounds (Revision.empty ""), Binary.decode bounds [||] with
        | Result.Error(BinaryError.InvalidLimits _), Result.Error(BinaryError.InvalidLimits _) -> ()
        | other -> failwithf "Invalid limits accepted: %A" other

[<Fact>]
let ``integer boolean and floating primitives match independent BARE vectors`` () =
    Assert.Equal<byte>([|0xEFuy;0xCDuy;0xABuy;0x89uy|], encoded BinaryRuntime.writeU32 0x89ABCDEFu)
    Assert.Equal<byte>(Array.create 8 255uy, encoded BinaryRuntime.writeI64 -1L)
    Assert.Equal<byte>([|0xACuy;2uy|], encoded BinaryRuntime.writeUInt 300UL)
    Assert.Equal<byte>([|1uy|], encoded BinaryRuntime.writeBool true)
    Assert.Equal<byte>([|0uy;0uy;0uy;0uy;0uy;0uy;0uy;128uy|], encoded BinaryRuntime.writeF64 (BitConverter.Int64BitsToDouble Int64.MinValue))
    Assert.Equal(300UL, decoded BinaryRuntime.readUInt [|0xACuy;2uy|])
    Assert.Equal(-1L, decoded BinaryRuntime.readI64 (Array.create 8 255uy))
    BinaryRuntime.readBool (readState limits [|2uy|]) |> malformed
    BinaryRuntime.readUInt (readState limits [|0x80uy;0uy|]) |> malformed
    BinaryRuntime.readUInt (readState limits (Array.append (Array.create 9 255uy) [|2uy|])) |> malformed

[<Fact>]
let ``arbitrary integers preserve canonical magnitude and sign`` () =
    for value, bytes in [0I, [|0uy;0uy|]; 256I, [|1uy;2uy;0uy;1uy|]; -256I, [|2uy;2uy;0uy;1uy|]] do
        Assert.Equal<byte>(bytes, encoded BinaryRuntime.writeBigInteger value)
        Assert.Equal(value, decoded BinaryRuntime.readBigInteger bytes)
    for value in [bigint.One <<< 4096; -(bigint.One <<< 4096) - 1I] do
        Assert.Equal(value, encoded BinaryRuntime.writeBigInteger value |> decoded BinaryRuntime.readBigInteger)
    for bytes in [[|0uy;1uy;0uy|]; [|1uy;0uy|]; [|2uy;1uy;0uy|]; [|3uy;1uy;1uy|]; [|1uy;2uy;1uy;0uy|]] do
        BinaryRuntime.readBigInteger (readState limits bytes) |> malformed

[<Fact>]
let ``decimal bits including signed scaled zero survive and invalid flags refuse`` () =
    for value in [Decimal.Zero; Decimal.MinValue; Decimal.MaxValue; Decimal(0,0,0,true,28uy); Decimal(125,0,0,false,2uy)] do
        let copy = encoded BinaryRuntime.writeDecimal value |> decoded BinaryRuntime.readDecimal
        Assert.Equal<int>(Decimal.GetBits value, Decimal.GetBits copy)
    let golden = Array.append [|125uy;0uy;0uy;0uy|] (Array.append (Array.zeroCreate 8) [|0uy;0uy;2uy;0uy|])
    Assert.Equal<byte>(golden, encoded BinaryRuntime.writeDecimal (Decimal(125,0,0,false,2uy)))
    for at, bad in [12,1uy; 14,29uy; 15,1uy] do
        let bytes = Array.zeroCreate 16
        bytes[at] <- bad
        BinaryRuntime.readDecimal (readState limits bytes) |> malformed

[<Fact>]
let ``strict text preserves supplementary characters and rejects substitutions`` () =
    Assert.Equal<byte>([|4uy;0xF0uy;0x9Fuy;0x98uy;0x80uy|], encoded BinaryRuntime.writeString "😀")
    for value in [""; "\u0000λ😀"; "\uFFFD"] do
        Assert.Equal(value, encoded BinaryRuntime.writeString value |> decoded BinaryRuntime.readString)
    for bytes in [[|1uy;0x80uy|]; [|2uy;0xC0uy;0x80uy|]; [|3uy;0xEDuy;0xA0uy;0x80uy|]; [|4uy;0xF4uy;0x90uy;0x80uy;0x80uy|]] do
        BinaryRuntime.readString (readState limits bytes) |> malformed
    BinaryRuntime.writeString (writeState limits) (String [|char 0xD800|]) |> malformed
    BinaryRuntime.writeString (writeState limits) null |> malformed

[<Fact>]
let ``collections reject duplicate and unordered keys and members`` () =
    let mapReader = BinaryRuntime.readMap BinaryRuntime.readU8 BinaryRuntime.readBool
    for bytes in [[|2uy;1uy;0uy;1uy;1uy|]; [|2uy;2uy;0uy;1uy;1uy|]] do
        mapReader (readState limits bytes) |> malformed
    let setReader = BinaryRuntime.readSet BinaryRuntime.readU8
    for bytes in [[|2uy;1uy;1uy|]; [|2uy;2uy;1uy|]] do
        setReader (readState limits bytes) |> malformed
    Assert.Equal<Map<byte,bool>>(Map.ofList [1uy,false;2uy,true], decoded mapReader [|2uy;1uy;0uy;2uy;1uy|])
    Assert.Equal<Set<byte>>(Set.ofList [1uy;2uy], decoded setReader [|2uy;1uy;2uy|])
    BinaryRuntime.readOption BinaryRuntime.readBool (readState limits [|2uy|]) |> malformed
    BinaryRuntime.readResult BinaryRuntime.readBool BinaryRuntime.readBool (readState limits [|2uy|]) |> malformed

[<Fact>]
let ``declared allocation counts and nested types are bounded`` () =
    BinaryRuntime.readArray BinaryRuntime.readU8 (readState limits [|0xFFuy;0xFFuy;0xFFuy;0xFFuy;15uy|]) |> exceeded "MaxCollectionLength"
    let nested = [1..300] |> List.fold (fun ty _ -> TypeIdentity.Sequence ty) Build.unitType
    BinaryGenerated.write_Fidelity_PSG_TypeIdentity (BinaryIndexed.initialWrite limits) nested |> exceeded "MaxDepth"
    let bounded = [1..30] |> List.fold (fun ty _ -> TypeIdentity.Sequence ty) Build.unitType
    let tooDeep = indexedEncoded BinaryGenerated.write_Fidelity_PSG_TypeIdentity bounded
    BinaryGenerated.read_Fidelity_PSG_TypeIdentity (indexedReadState {limits with MaxDepth = 10} tooDeep) |> exceeded "MaxDepth"

[<Fact>]
let ``a node identity has an independent fixed directory golden vector`` () =
    // count=2, tag at offset40 length1, int32 identity at offset41 length4.
    let golden = Convert.FromHexString("020000000000000028000000000000000100000000000000290000000000000004000000000000000007000000")
    Assert.Equal<byte>(golden, indexedEncoded BinaryGenerated.write_Fidelity_PSG_NodeId (NodeId 7))
    let value, _ = BinaryGenerated.read_Fidelity_PSG_NodeId (indexedReadState limits golden) |> take
    Assert.Equal(NodeId 7, value)

[<Fact>]
let ``arbitrary node reads work from a relocated source without visiting siblings`` () =
    let bytes = Binary.encode limits Build.bindingWithLiteral |> take
    let backing = Array.concat [Array.create 137 0xCCuy; bytes; Array.create 29 0xDDuy]
    let reads = ResizeArray<uint64 * int>()
    let source = BAREWire.Memory.ByteSource.create (uint64 bytes.Length) (fun offset count ->
        reads.Add(offset, count)
        Some(Array.sub backing (137 + int offset) count))
    let view = Binary.openSource limits source |> take
    reads.Clear()
    for id in [2;1;2] do
        let node = Binary.tryNode (NodeId id) view |> take |> Option.get
        Assert.Equal(Build.bindingWithLiteral.Nodes[NodeId id], node)
    Assert.True(reads |> Seq.forall(fun (_, length) -> length < bytes.Length), "Random access copied the whole revision")
    Assert.Equal(None, Binary.tryNode (NodeId 999) view |> take)
    Assert.Equal(Build.bindingWithLiteral, Binary.readRevision view |> take)

[<Fact>]
let ``opening and reading one node does not hide a malformed sibling`` () =
    let bytes = Binary.encode limits Build.bindingWithLiteral |> take
    let nodes = child bytes 64 1
    let secondNode = child bytes (child bytes nodes 2) 1
    // A valid directory at the node-map level does not validate node payloads.
    BAREWire.Encoding.Encoder.writeU32 bytes (secondNode + 4) 1u |> ignore
    let view = Binary.openSource limits (BAREWire.Memory.ByteSource.ofArray bytes) |> take
    Assert.True((Binary.tryNode (NodeId 1) view |> take).IsSome)
    Binary.tryNode (NodeId 2) view |> malformed
    Binary.readRevision view |> malformed

[<Fact>]
let ``indexed offsets counts overlap holes and duplicate node keys are refused`` () =
    let original = Binary.encode limits Build.bindingWithLiteral |> take
    for corrupt in
        [ (fun bytes -> BAREWire.Encoding.Encoder.writeU64 bytes 48 UInt64.MaxValue |> ignore)
          (fun bytes -> BAREWire.Encoding.Encoder.writeU64 bytes (64 + 8) 64UL |> ignore)
          (fun bytes -> BAREWire.Encoding.Encoder.writeU64 bytes (64 + 16) UInt64.MaxValue |> ignore)
          (fun bytes -> BAREWire.Encoding.Encoder.writeU32 bytes 64 UInt32.MaxValue |> ignore)
          (fun bytes -> BAREWire.Encoding.Encoder.writeU32 bytes (64 + 4) 1u |> ignore)
          (fun bytes ->
              let nodes = child bytes 64 1
              let key = child bytes (child bytes nodes 2) 0
              BAREWire.Encoding.Encoder.writeI32 bytes (child bytes key 1) 1 |> ignore) ] do
        let bytes = Array.copy original
        corrupt bytes
        Assert.True(Binary.decode limits bytes |> Result.isError)

[<Fact>]
let ``host disposal and access exceptions are typed source failures`` () =
    let bytes = Binary.encode limits Build.bindingWithLiteral |> take
    let mutable available = true
    let source = BAREWire.Memory.ByteSource.create (uint64 bytes.Length) (fun offset count ->
        if available then Some(Array.sub bytes (int offset) count)
        else raise (ObjectDisposedException "test byte source"))
    let view = Binary.openSource limits source |> take
    available <- false
    match Binary.tryNode (NodeId 1) view, Binary.tryNode (NodeId 999) view, Binary.readRevision view with
    | Result.Error(BinaryError.SourceUnavailable _), Result.Error(BinaryError.SourceUnavailable _), Result.Error(BinaryError.SourceUnavailable _) -> ()
    | other -> failwithf "Disposed source escaped typed refusal: %A" other

[<Fact>]
let ``a scalar leaf exceeding its declared cap is refused before host allocation`` () =
    let bytes = Binary.encode limits Build.bindingWithLiteral |> take
    let nodes = child bytes 64 1
    let node = child bytes (child bytes nodes 2) 1
    let file = child bytes (child bytes node 2) 0
    let mutable copiedExcess = false
    let source = BAREWire.Memory.ByteSource.create (uint64 bytes.Length) (fun offset count ->
        if offset = uint64 file && count > 10 then copiedExcess <- true
        Some(Array.sub bytes (int offset) count))
    let view = Binary.openSource {limits with MaxStringBytes = 0} source |> take
    Binary.tryNode (NodeId 2) view |> exceeded "MaxStringBytes"
    Assert.False(copiedExcess, "Reader requested the oversized string leaf before enforcing its byte limit")

[<Fact>]
let ``collection caps refuse directory tables before host allocation`` () =
    let bytes = Binary.encode limits Build.bindingWithLiteral |> take
    let nodes = child bytes 64 1
    let bounds = {limits with MaxCollectionLength = 0}
    let empty = Build.revision []
    Assert.Equal(empty, Binary.encode bounds empty |> take |> Binary.decode bounds |> take)
    for openIndexOnly in [true; false] do
        let mutable tableRead = false
        let source = BAREWire.Memory.ByteSource.create (uint64 bytes.Length) (fun offset count ->
            if offset = uint64 (nodes + 8) then tableRead <- true
            Some(Array.sub bytes (int offset) count))
        if openIndexOnly then Binary.openSource bounds source |> exceeded "MaxCollectionLength"
        else
            let location : BinaryIndexed.Location = {Offset = 64UL; Length = uint64 (bytes.Length - 64)}
            BinaryGenerated.readRevision (BinaryIndexed.initialRead bounds source location) |> exceeded "MaxCollectionLength"
        Assert.False(tableRead, "Collection directory copied before its declared cap was checked")

[<Fact>]
let ``known record arities refuse directory tables before host allocation`` () =
    for rootRecord in [true; false] do
        let bytes = Binary.encode limits Build.bindingWithLiteral |> take
        let at = if rootRecord then 64 else child bytes (child bytes (child bytes 64 1) 1) 1
        let count, _ = BAREWire.Encoding.Decoder.readU32 bytes at
        BAREWire.Encoding.Encoder.writeU32 bytes at (count + 1u) |> ignore
        let mutable tableRead = false
        let source = BAREWire.Memory.ByteSource.create (uint64 bytes.Length) (fun offset count ->
            if offset = uint64 (at + 8) then tableRead <- true
            Some(Array.sub bytes (int offset) count))
        if rootRecord then Binary.openSource limits source |> malformed
        else
            let view = Binary.openSource limits source |> take
            Binary.tryNode (NodeId 1) view |> malformed
        Assert.False(tableRead, "Known record directory copied before its arity was checked")

[<Fact>]
let ``leaf value budgets and nested depth refuse before reading owned ranges`` () =
    let check reader writer value remaining =
        let bytes = indexedEncoded writer value
        let mutable reads = 0
        let source = BAREWire.Memory.ByteSource.create (uint64 bytes.Length) (fun offset count ->
            reads <- reads + 1
            Some(Array.sub bytes (int offset) count))
        let location : BinaryIndexed.Location = {Offset = 0UL; Length = uint64 bytes.Length}
        let state = {BinaryIndexed.initialRead limits source location with Remaining = remaining}
        reader state |> exceeded "MaxValues"
        Assert.Equal(0, reads)
    check BinaryIndexed.readU8 BinaryIndexed.writeU8 1uy 0
    check BinaryIndexed.readString BinaryIndexed.writeString "value" 1
    check BinaryIndexed.readBigInteger BinaryIndexed.writeBigInteger 100I 2
    check BinaryIndexed.readDecimal BinaryIndexed.writeDecimal 10M 3
    let bytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_TypeIdentity (TypeIdentity.Sequence Build.unitType)
    let inner = child bytes 0 1
    let mutable nestedRead = false
    let source = BAREWire.Memory.ByteSource.create (uint64 bytes.Length) (fun offset count ->
        if offset = uint64 inner then nestedRead <- true
        Some(Array.sub bytes (int offset) count))
    let location : BinaryIndexed.Location = {Offset = 0UL; Length = uint64 bytes.Length}
    BinaryGenerated.read_Fidelity_PSG_TypeIdentity (BinaryIndexed.initialRead {limits with MaxDepth = 1} source location) |> exceeded "MaxDepth"
    Assert.False(nestedRead, "Nested directory read before depth was checked")

[<Fact>]
let ``snapshot borrow participant roles come from ObligationBody rather than premise variables`` () =
    let body = ObligationBody.SnapshotBorrowBound(NodeId 1, NodeId 2, NodeId 3, NodeId 4, 2I, 3I, 1I, 3I)
    let expectedRoles =
        [ "count", "snapshot_count"
          "snapshot", "snapshot_copy_extent"
          "copy", "snapshot_copy_extent"
          "allocation", "snapshot_allocation_capacity"
          "minimum", "snapshot_count"
          "maximum", "snapshot_count" ]
    Assert.Equal<(string * string) list>(expectedRoles, ObligationBody.participantRoles body)
    let baseProjection =
        SnapshotBorrowProof.ofBounds (NodeId 1) (NodeId 2) (NodeId 3) (NodeId 4) 2I 3I 1I 3I |> take
    Assert.Equal<(string * string) list>(expectedRoles, ResourceProof.participantRoles baseProjection)
    let helperVar = ResourceProof.Expr.Variable "snapshot_helper"
    let countVar = ResourceProof.Expr.Variable "snapshot_count"
    let zero = ResourceProof.Expr.Integer 0I
    let helperProjection =
        { baseProjection with
            Declarations = baseProjection.Declarations @ [ "snapshot_helper", ResourceProof.Sort.Integer ]
            Premises =
                ResourceProof.Expr.And
                    [ baseProjection.Premises
                      ResourceProof.Expr.Equal(helperVar, countVar)
                      ResourceProof.Expr.LessOrEqual(zero, helperVar) ] }
    Assert.Contains("snapshot_helper", ResourceProof.freeVariables helperProjection.Premises)
    Assert.DoesNotContain("snapshot_helper", ResourceProof.freeVariables helperProjection.Conclusion)
    Assert.Equal<string list>(
        [ "snapshot_allocation_capacity"; "snapshot_copy_extent"; "snapshot_count" ],
        ResourceProof.participantVariables helperProjection)
    Assert.Empty(ResourceProof.missingParticipantVariables helperProjection)
    let ignoredConclusion = { baseProjection with Conclusion = ResourceProof.Expr.LessOrEqual(zero, countVar) }
    Assert.Equal<string list>(
        [ "snapshot_allocation_capacity"; "snapshot_copy_extent" ],
        ResourceProof.missingParticipantVariables ignoredConclusion)

[<Fact>]
let ``foreign result coverage models totality and claim over symbolic hypotheses and guards all conclusion clauses`` () =
    let projection =
        ForeignResultCoverage.project
            (ForeignResultBound.Constant 0I)
            (ForeignResultBound.Constant 1I)
            []
            (ValueRange.Bounded(0I, 10I))
            (ValueRange.Bounded(0I, 10I))
            (ValueRange.Bounded(0I, 10I))
        |> take
    Assert.Empty(ForeignResultCoverage.missingParticipantVariables projection)
    let clauses = ForeignResultCoverage.anchoredNonVacuityQueries "foreign_const_bounds" projection
    Assert.Equal(7, clauses.Length)
    Assert.Equal<string list>(
        [ "(<= foreign_hypothesis_lower foreign_hypothesis_upper)"
          "(<= foreign_hypothesis_lower foreign_abi_upper)"
          "(<= foreign_abi_lower foreign_hypothesis_upper)"
          "(<= foreign_result_lower foreign_result)"
          "(<= foreign_result foreign_result_upper)"
          "(<= foreign_destination_lower foreign_result)"
          "(<= foreign_result foreign_destination_upper)" ],
        clauses |> List.map (fun (_, text, _) -> text))
    match
        ForeignResultCoverage.project
            (ForeignResultBound.Constant 0I)
            (ForeignResultBound.Constant 1I)
            []
            (ValueRange.Bounded(0I, 10I))
            (ValueRange.Bounded(0I, 10I))
            (ValueRange.Bounded(10I, 0I))
    with
    | Result.Error reason -> Assert.Equal("Foreign result coverage has an empty ABI enclosure", reason)
    | Result.Ok _ -> failwith "Inverted ABI enclosure was accepted"
    let droppedTotalityVar =
        { projection with
            Totality = ForeignResultCoverage.Predicate.LessOrEqual(ForeignResultCoverage.Term.HypothesisLower, ForeignResultCoverage.Term.HypothesisUpper)
            Conclusion =
                ForeignResultCoverage.Predicate.And
                    [ ForeignResultCoverage.Predicate.LessOrEqual(ForeignResultCoverage.Term.HypothesisLower, ForeignResultCoverage.Term.HypothesisUpper)
                      projection.Claim ] }
    Assert.Equal<string list>(
        [ "foreign_abi_lower"; "foreign_abi_upper" ],
        ForeignResultCoverage.missingParticipantVariables droppedTotalityVar)

[<Fact>]
let ``resource conversion settles unit alignment structurally and guards non-unit alignment`` () =
    let aligned8Model : ResourceConversionModel =
        { Declaration = NodeId 10
          Acquisition = NodeId 11
          Import = NodeId 12
          OptionType = TypeIdentity.Error "test_option"
          HandleType = TypeIdentity.Error "test_handle"
          Core = NodeId 13
          PointerBits = 64
          SelectedPointerBits = 64
          HandleBytes = 8
          HandleAlignment = 8
          OptionBytes = 16
          OptionAlignment = 8
          PayloadOffset = 8
          TagBits = 32
          TagBytes = 4
          CaseCount = 2
          NoneCase = 0
          SomeCase = 1
          Arms =
              [ { NativeNonNull = false; CaseOrdinal = 0; PayloadOrigin = None }
                { NativeNonNull = true; CaseOrdinal = 1; PayloadOrigin = Some(NodeId 11) } ] }
    let unitAlignedModel =
        { aligned8Model with
            HandleAlignment = 1
            OptionAlignment = 1
            PayloadOffset = 4
            OptionBytes = 12 }
    let unitProjection = ResourceProof.ofConversion unitAlignedModel |> take
    Assert.Empty(ResourceProof.missingParticipantVariables unitProjection)
    let unitClauses = ResourceProof.anchoredNonVacuityQueries "resource_unit_alignment" unitProjection
    Assert.Equal(7, unitClauses.Length)
    Assert.DoesNotContain(unitClauses, fun (_, text, _) -> text.Contains "(mod resource_payload_offset")

    let aligned8Projection = ResourceProof.ofConversion aligned8Model |> take
    Assert.Empty(ResourceProof.missingParticipantVariables aligned8Projection)
    let aligned8Clauses = ResourceProof.anchoredNonVacuityQueries "resource_aligned_8" aligned8Projection
    Assert.Equal(8, aligned8Clauses.Length)
    let _, clause7Text, _ = aligned8Clauses[7]
    Assert.Equal("(= (mod resource_payload_offset 8) 0)", clause7Text)

    let makeCleanupModel (convModel: ResourceConversionModel) : ResourceCleanupModel =
        { Acquisition = NodeId 11
          Declaration = NodeId 10
          Release = NodeId 14
          Conversion = NodeId 15
          ConversionModel = convModel
          Entry = 0
          Points =
              [ { Label = 0; Site = NodeId 19; Context = []; Port = EvaluationPort.Entry; Event = None }
                { Label = 1; Site = NodeId 19; Context = []; Port = EvaluationPort.OperandEntry 0; Event = None }
                { Label = 2; Site = NodeId 11; Context = [0]; Port = EvaluationPort.Entry; Event = None }
                { Label = 3; Site = NodeId 11; Context = [0]; Port = EvaluationPort.Exit; Event = Some ResourceFlowEvent.Acquisition }
                { Label = 4; Site = NodeId 19; Context = []; Port = EvaluationPort.OperandExit 0; Event = None }
                { Label = 5; Site = NodeId 19; Context = []; Port = EvaluationPort.OperandEntry 1; Event = None }
                { Label = 6; Site = NodeId 20; Context = [1]; Port = EvaluationPort.Entry; Event = None }
                { Label = 7; Site = NodeId 20; Context = [1]; Port = EvaluationPort.Exit; Event = Some(ResourceFlowEvent.Release(NodeId 11, NodeId 14)) }
                { Label = 8; Site = NodeId 19; Context = []; Port = EvaluationPort.OperandExit 1; Event = None }
                { Label = 9; Site = NodeId 19; Context = []; Port = EvaluationPort.Exit; Event = None } ]
          Relations =
              [ { Role = ResourceEvaluationRole.Root; Ordinal = 0; Sources = [NodeId 19]; Target = NodeId 19 }
                { Role = ResourceEvaluationRole.Operand EvaluationAccess.Value; Ordinal = 0; Sources = [NodeId 19; NodeId 11]; Target = NodeId 19 }
                { Role = ResourceEvaluationRole.Flow(EvaluationPort.Entry, EvaluationPort.OperandEntry 0, EvaluationTransfer.Continue); Ordinal = 0; Sources = [NodeId 19]; Target = NodeId 19 }
                { Role = ResourceEvaluationRole.Flow(EvaluationPort.Entry, EvaluationPort.Exit, EvaluationTransfer.Continue); Ordinal = 0; Sources = [NodeId 11]; Target = NodeId 11 }
                { Role = ResourceEvaluationRole.Flow(EvaluationPort.OperandExit 0, EvaluationPort.Exit, EvaluationTransfer.WhenCase 0); Ordinal = 1; Sources = [NodeId 19]; Target = NodeId 19 }
                { Role = ResourceEvaluationRole.Flow(EvaluationPort.OperandExit 0, EvaluationPort.OperandEntry 1, EvaluationTransfer.WhenCase 1); Ordinal = 2; Sources = [NodeId 19]; Target = NodeId 19 }
                { Role = ResourceEvaluationRole.Operand EvaluationAccess.Value; Ordinal = 1; Sources = [NodeId 19; NodeId 20]; Target = NodeId 19 }
                { Role = ResourceEvaluationRole.Flow(EvaluationPort.Entry, EvaluationPort.Exit, EvaluationTransfer.Continue); Ordinal = 0; Sources = [NodeId 20]; Target = NodeId 20 }
                { Role = ResourceEvaluationRole.Flow(EvaluationPort.OperandExit 1, EvaluationPort.Exit, EvaluationTransfer.Continue); Ordinal = 3; Sources = [NodeId 19]; Target = NodeId 19 } ]
          Edges =
              [ { From = 0; To = 1; Relation = 2; Connection = ResourceFlowConnection.Local; Transfer = EvaluationTransfer.Continue }
                { From = 1; To = 2; Relation = 1; Connection = ResourceFlowConnection.OperandEntry; Transfer = EvaluationTransfer.Continue }
                { From = 2; To = 3; Relation = 3; Connection = ResourceFlowConnection.Local; Transfer = EvaluationTransfer.Continue }
                { From = 3; To = 4; Relation = 1; Connection = ResourceFlowConnection.OperandExit; Transfer = EvaluationTransfer.Continue }
                { From = 4; To = 9; Relation = 4; Connection = ResourceFlowConnection.Local; Transfer = EvaluationTransfer.WhenCase 0 }
                { From = 4; To = 5; Relation = 5; Connection = ResourceFlowConnection.Local; Transfer = EvaluationTransfer.WhenCase 1 }
                { From = 5; To = 6; Relation = 6; Connection = ResourceFlowConnection.OperandEntry; Transfer = EvaluationTransfer.Continue }
                { From = 6; To = 7; Relation = 7; Connection = ResourceFlowConnection.Local; Transfer = EvaluationTransfer.Continue }
                { From = 7; To = 8; Relation = 6; Connection = ResourceFlowConnection.OperandExit; Transfer = EvaluationTransfer.Continue }
                { From = 8; To = 9; Relation = 8; Connection = ResourceFlowConnection.Local; Transfer = EvaluationTransfer.Continue } ]
          Cases =
              [ { Site = NodeId 19
                  Subject = NodeId 11
                  Domain = [0; 1]
                  Arms =
                      [ { Ordinal = Some 0; Body = NodeId 21; BooleanResult = None }
                        { Ordinal = Some 1; Body = NodeId 20; BooleanResult = None } ] } ]
          LiteralGuards = []
          Exits = [9] }

    let cleanupUnitProjection = ResourceProof.ofCleanup (makeCleanupModel unitAlignedModel) |> take
    Assert.Empty(ResourceProof.missingParticipantVariables cleanupUnitProjection)
    Assert.Contains(("origin_11", "resource_origin_11"), cleanupUnitProjection.ParticipantRoles)
    Assert.DoesNotContain(("origin_20", "resource_origin_20"), cleanupUnitProjection.ParticipantRoles)
    Assert.DoesNotContain("resource_origin_20", cleanupUnitProjection.Declarations |> List.map fst)
    Assert.DoesNotContain("resource_origin_20", ResourceProof.freeVariables cleanupUnitProjection.Conclusion)
    let cleanupUnitClauses = ResourceProof.anchoredNonVacuityQueries "resource_cleanup_unit" cleanupUnitProjection
    Assert.Equal(28, cleanupUnitClauses.Length)
    Assert.Contains(cleanupUnitClauses, fun (_, text, _) -> text.Contains "(= resource_origin_11 11)")

    let restoredReleaseOriginProjection =
        { cleanupUnitProjection with
            Declarations = cleanupUnitProjection.Declarations @ [ "resource_origin_20", ResourceProof.Sort.Integer ]
            ParticipantRoles = cleanupUnitProjection.ParticipantRoles @ [ "origin_20", "resource_origin_20" ]
            Conclusion =
                ResourceProof.Expr.And(
                    ResourceProof.conjuncts cleanupUnitProjection.Conclusion
                    @ [ ResourceProof.Expr.Implies(
                            ResourceProof.Expr.Variable "resource_nonnull",
                            ResourceProof.Expr.Equal(
                                ResourceProof.Expr.Variable "resource_origin_20",
                                ResourceProof.Expr.Integer 11I)) ]) }
    Assert.Equal<string list>(
        [ "resource_origin_20" ],
        ResourceProof.missingParticipantVariables restoredReleaseOriginProjection)

[<Fact>]
let ``binary codec roundtrips separated witness region digests and proof support coverage bit for bit`` () =
    let literal id parent =
        { Build.node id (SemanticKind.Literal(NativeLiteral.Bool true)) [] with Parent = Some(NodeId parent); Type = Build.boolType }
    let binding id name child =
        { Build.node id (SemanticKind.Binding(name, false, false, None)) [child] with Type = Build.boolType }
    let baseRevision =
        Build.revision [
            binding 1 "alpha" 2; literal 2 1
            binding 3 "beta" 4; literal 4 3
            binding 5 "gamma" 6; literal 6 5
            binding 7 "entry" 8; literal 8 7 ]
    let pLocal : ProofSupportParticipant =
        { Address = "module:Codec/binding:alpha/0"; Role = ParticipantRole.Site; Ordinal = 0; Group = "module:Codec/binding:alpha/0" }
    let pShared : ProofSupportParticipant =
        { Address = "module:Codec/binding:beta/1"; Role = ParticipantRole.CalleeArgument; Ordinal = 1; Group = "module:Codec/binding:alpha/0" }
    let pGlobal : ProofSupportParticipant =
        { Address = "module:Codec/binding:gamma/0"; Role = ParticipantRole.RepresentationDeclaration; Ordinal = 0; Group = "module:Codec/binding:gamma/0" }
    let censuses : ProofSupportCensus list =
        [ { Identity = "numericInterface:cmp"; Kind = ProofSupportCensusKind.NumericInterface; Entries = Set.ofList ["Alloy.Int32.cmp"; "Alloy.Int32.eq"] }
          { Identity = "platform:abi"; Kind = ProofSupportCensusKind.PlatformLayout; Entries = Set.singleton "sysv-x86_64" } ]
    let regions : WitnessRegion list =
        [ { Identity = "callable:Codec:alpha"; Flavor = WitnessRegionKind.ScalarCallable
            Root = Some(NodeId 1); Anchor = Some(NodeId 1); Path = []
            Members = Set.ofList [NodeId 1; NodeId 2]; Supports = Set.ofList [NodeId 1; NodeId 2]
            OwnerSupport = SupportKey.WholeOwningAnalysisRegion "owner:alpha"
            CallableInterfaceDigest = CallableInterfaceDigest "callable-interface:sha256:1111aaaa"
            SemanticRealizationDigest = SemanticRealizationDigest "semantic-realization:sha256:2222bbbb"
            CanonicalProofSupportDigest = CanonicalProofSupportDigest "proof-support:sha256:3333cccc"
            ProofSupportCoverage = ProofSupportCoverage.Local([pLocal], [])
            Dependencies = Set.empty }
          { Identity = "callable:Codec:beta"; Flavor = WitnessRegionKind.ScalarCallable
            Root = Some(NodeId 3); Anchor = Some(NodeId 3); Path = []
            Members = Set.ofList [NodeId 3; NodeId 4]; Supports = Set.ofList [NodeId 1; NodeId 2; NodeId 3; NodeId 4]
            OwnerSupport = SupportKey.WholeOwningAnalysisRegion "owner:beta"
            CallableInterfaceDigest = CallableInterfaceDigest "callable-interface:sha256:4444dddd"
            SemanticRealizationDigest = SemanticRealizationDigest "semantic-realization:sha256:5555eeee"
            CanonicalProofSupportDigest = CanonicalProofSupportDigest "proof-support:sha256:6666ffff"
            ProofSupportCoverage = ProofSupportCoverage.Shared(Set.ofList ["callable:Codec:alpha"; "callable:Codec:beta"], [pShared], [])
            Dependencies = Set.singleton "callable:Codec:alpha" }
          { Identity = "callable:Codec:gamma"; Flavor = WitnessRegionKind.ScalarCallable
            Root = Some(NodeId 5); Anchor = Some(NodeId 5); Path = []
            Members = Set.ofList [NodeId 5; NodeId 6]; Supports = Set.ofList [NodeId 5; NodeId 6]
            OwnerSupport = SupportKey.WholeOwningAnalysisRegion "owner:gamma"
            CallableInterfaceDigest = CallableInterfaceDigest "callable-interface:sha256:77770000"
            SemanticRealizationDigest = SemanticRealizationDigest "semantic-realization:sha256:88881111"
            CanonicalProofSupportDigest = CanonicalProofSupportDigest "proof-support:sha256:99992222"
            ProofSupportCoverage = ProofSupportCoverage.Global([pGlobal], censuses)
            Dependencies = Set.empty }
          { Identity = "common"; Flavor = WitnessRegionKind.Common
            Root = None; Anchor = None; Path = []
            Members = Set.ofList [NodeId 7; NodeId 8]; Supports = Set.ofList [NodeId 1; NodeId 2; NodeId 3; NodeId 4; NodeId 5; NodeId 6; NodeId 7; NodeId 8]
            OwnerSupport = SupportKey.WholeOwningAnalysisRegion "owner:common"
            CallableInterfaceDigest = CallableInterfaceDigest "callable-interface:sha256:aaaa3333"
            SemanticRealizationDigest = SemanticRealizationDigest "semantic-realization:sha256:bbbb4444"
            CanonicalProofSupportDigest = CanonicalProofSupportDigest "proof-support:sha256:cccc5555"
            ProofSupportCoverage = ProofSupportCoverage.Unclassified("common-whole-revision-envelope", Set.ofList ["owner:common"; "module:Codec"])
            Dependencies = Set.ofList ["callable:Codec:alpha"; "callable:Codec:beta"; "callable:Codec:gamma"] } ]
    let expected =
        { baseRevision with
            Codata = { baseRevision.Codata with WitnessSegmentation = Some { Version = 1; Regions = regions } } }
    let bytes = Binary.encode limits expected |> take
    let roundtripped = Binary.decode limits bytes |> take
    let reencoded = Binary.encode limits roundtripped |> take
    Assert.Equal<byte array>(bytes, reencoded)
    Assert.Equal<WitnessSegmentation option>(expected.Codata.WitnessSegmentation, roundtripped.Codata.WitnessSegmentation)
    let substituted =
        let badRegions = regions |> List.map (fun r ->
            if r.Identity = "callable:Codec:alpha" then
                { r with CanonicalProofSupportDigest = CanonicalProofSupportDigest "semantic-realization:sha256:2222bbbb" }
            else r)
        { expected with Codata = { expected.Codata with WitnessSegmentation = Some { Version = 1; Regions = badRegions } } }
    match Binary.encode limits substituted with
    | Result.Error(BinaryError.InvalidRevision failures) ->
        Assert.Contains(failures, fun v -> v.Part = "Codata.WitnessSegmentation.Regions.CanonicalProofSupportDigest" && v.Reason.Contains("[WSEG-003]"))
    | other -> failwithf "Expected cross-digest substitution binary encode refusal, got: %A" other
    let emptyUnclassified =
        let badRegions = regions |> List.map (fun r ->
            if r.Identity = "common" then
                { r with ProofSupportCoverage = ProofSupportCoverage.Unclassified("common-whole-revision-envelope", Set.empty) }
            else r)
        { expected with Codata = { expected.Codata with WitnessSegmentation = Some { Version = 1; Regions = badRegions } } }
    match Binary.encode limits emptyUnclassified with
    | Result.Error(BinaryError.InvalidRevision failures) ->
        Assert.Contains(failures, fun v -> v.Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage" && v.Reason.Contains("[WSEG-005]"))
    | other -> failwithf "Expected empty-support unclassified binary encode refusal, got: %A" other

[<Fact>]
let ``zero-copy read-only buffer borrowed view and buffer absence contracts survive binary roundtrip`` () =
    let roBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryScalar (BoundaryScalar.ReadOnlyBytes(NodeId 210))
    Assert.Equal(BoundaryScalar.ReadOnlyBytes(NodeId 210), BinaryGenerated.read_Fidelity_PSG_BoundaryScalar (indexedReadState limits roBytes) |> take |> fst)
    let borrowedBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryScalar (BoundaryScalar.BorrowedBytes(NodeId 230))
    Assert.Equal(BoundaryScalar.BorrowedBytes(NodeId 230), BinaryGenerated.read_Fidelity_PSG_BoundaryScalar (indexedReadState limits borrowedBytes) |> take |> fst)
    let roDecl : BoundaryReadOnlyBufferDeclaration =
        { Identity = NodeId 210; Declaration = NodeId 211; Body = NodeId 212
          Formals = [NodeId 213; NodeId 214]; Descriptor = NodeId 215
          Parameter = 0; CountParameter = Some 1
          BufferFormal = NodeId 213; CountFormal = Some(NodeId 214)
          Contract =
            { Binding = "Libc.write"; Parameter = 0
              Extent = BAREWire.Descriptors.ReadOnlyBufferExtent.ExplicitCount 1
              Content = BAREWire.Descriptors.BorrowedContent.RawBytes
              Retention = BAREWire.Descriptors.BufferRetention.DuringCall
              Hypothesis = { Identity = "ro-hyp"; Version = "1"; Source = "fixture" } }
          DeclarationFacts = Map.empty
          Participants = ParticipantEvidence.Established [{ Role = ParticipantRole.ReadOnlyBufferDeclaration; Node = NodeId 210; Ordinal = 0; Group = NodeId 210 }] }
    let roUse : BoundaryReadOnlyBufferUse =
        { Call = NodeId 220; Declaration = NodeId 210; Parameter = 0; Buffer = NodeId 221
          Residence = NodeId 222; Retirements = []; Copies = 0
          Crossing = BoundaryReadOnlyBufferCrossing.ExplicitZeroCopy(1, NodeId 223, 64I, NodeId 224)
          RetentionProof = NodeId 225; AccessExclusivityProof = None
          Participants = ParticipantEvidence.Established [{ Role = ParticipantRole.ReadOnlyBufferCall; Node = NodeId 220; Ordinal = 0; Group = NodeId 220 }] }
    let viewDecl : BoundaryBorrowedResultViewDeclaration =
        { Identity = NodeId 230; Declaration = NodeId 231; Body = NodeId 232
          Formals = [NodeId 233]; Descriptor = NodeId 234; OwnerParameter = 0; OwnerFormal = NodeId 233
          Contract =
            { Binding = "SQLite.errmsg"; Content = BAREWire.Descriptors.BorrowedContent.Utf8Text
              Extent = BAREWire.Descriptors.BorrowedExtent.NulTerminated; Owner = 0
              InvalidatedBy = [| BAREWire.Descriptors.BorrowInvalidation.AnyOwnerCall |]
              Hypothesis = { Identity = "view-hyp"; Version = "1"; Source = "fixture" } }
          DeclarationFacts = Map.empty
          Participants = ParticipantEvidence.Established [{ Role = ParticipantRole.BorrowedResultViewDeclaration; Node = NodeId 230; Ordinal = 0; Group = NodeId 230 }] }
    let viewUse : BoundaryBorrowedResultViewUse =
        { Call = NodeId 240; Declaration = NodeId 230; Owner = NodeId 241; View = NodeId 242
          CompanionCall = None; CompanionArguments = []; CallOrder = 1
          Invalidations = [NodeId 243]; InvalidationOrders = [5]
          Reads = [NodeId 244]; ReadOrders = [2]
          NullToNoneBoundary = true; ScopeProof = NodeId 245
          Participants = ParticipantEvidence.Established [{ Role = ParticipantRole.BorrowedResultViewCall; Node = NodeId 240; Ordinal = 0; Group = NodeId 240 }] }
    let absence : BoundaryBufferAbsence =
        { Quote = NodeId 250; DescriptorBinding = NodeId 251; Record = NodeId 252
          Import = NodeId 215; Parameter = 0; Formal = NodeId 213; BufferDeclaration = NodeId 210
          Contract = { Binding = "SQLite.open_v2"; Parameter = 0; Hypothesis = { Identity = "abs-hyp"; Version = "1"; Source = "fixture" } }
          SourcePath = [NodeId 250; NodeId 252]
          Inputs = [BufferAbsenceInputRole.Binding, [NodeId 253]]
          DeclarationFacts = Map.empty }
    let absenceSel : BoundaryBufferAbsenceSelection =
        { Construction = NodeId 254; CaseOrdinal = 0; Payload = None; Absence = NodeId 250
          Transport = [NodeId 254; NodeId 221]; Obligation = NodeId 255 }
    let absenceChoice = BoundaryBufferAbsenceChoice.Direct absenceSel
    let countedEntry : BoundaryCountedEntryArray =
        { Identity = NodeId 260; Import = NodeId 215; Parameter = 0; Invocation = NodeId 261
          Contract =
            { Binding = "SQLite.create_function_v2"; Parameter = 0; Argument = 1; CountArgument = 0
              Element = BAREWire.Descriptors.CountedElement.Handle "sqlite3_value" }
          DeclarationFacts = Map.empty
          Participants = ParticipantEvidence.Established [{ Role = ParticipantRole.CountedEntryArrayDeclaration; Node = NodeId 260; Ordinal = 0; Group = NodeId 260 }] }
    let b1 = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryReadOnlyBufferDeclaration roDecl
    let a1, s1 = indexedReadState limits b1 |> BinaryGenerated.read_Fidelity_PSG_BoundaryReadOnlyBufferDeclaration |> take
    Assert.Equal(roDecl, a1); Assert.Equal(0, s1.Depth)
    let b2 = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryReadOnlyBufferUse roUse
    let a2, s2 = indexedReadState limits b2 |> BinaryGenerated.read_Fidelity_PSG_BoundaryReadOnlyBufferUse |> take
    Assert.Equal(roUse, a2); Assert.Equal(0, s2.Depth)
    let b3 = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryBorrowedResultViewDeclaration viewDecl
    let a3, s3 = indexedReadState limits b3 |> BinaryGenerated.read_Fidelity_PSG_BoundaryBorrowedResultViewDeclaration |> take
    Assert.Equal(viewDecl, a3); Assert.Equal(0, s3.Depth)
    let b4 = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryBorrowedResultViewUse viewUse
    let a4, s4 = indexedReadState limits b4 |> BinaryGenerated.read_Fidelity_PSG_BoundaryBorrowedResultViewUse |> take
    Assert.Equal(viewUse, a4); Assert.Equal(0, s4.Depth)
    let b5 = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryBufferAbsence absence
    let a5, s5 = indexedReadState limits b5 |> BinaryGenerated.read_Fidelity_PSG_BoundaryBufferAbsence |> take
    Assert.Equal(absence, a5); Assert.Equal(0, s5.Depth)
    let b6 = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryBufferAbsenceSelection absenceSel
    let a6, s6 = indexedReadState limits b6 |> BinaryGenerated.read_Fidelity_PSG_BoundaryBufferAbsenceSelection |> take
    Assert.Equal(absenceSel, a6); Assert.Equal(0, s6.Depth)
    let b7 = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryBufferAbsenceChoice absenceChoice
    let a7, s7 = indexedReadState limits b7 |> BinaryGenerated.read_Fidelity_PSG_BoundaryBufferAbsenceChoice |> take
    Assert.Equal(absenceChoice, a7); Assert.Equal(0, s7.Depth)
    let b8 = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryCountedEntryArray countedEntry
    let a8, s8 = indexedReadState limits b8 |> BinaryGenerated.read_Fidelity_PSG_BoundaryCountedEntryArray |> take
    Assert.Equal(countedEntry, a8); Assert.Equal(0, s8.Depth)
    let ext = BoundaryCallbackExtent.Retained(0, [| BAREWire.Descriptors.RetentionRelease.Redefinition [| 1; 2 |] |])
    let b9 = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundaryCallbackExtent ext
    let a9, s9 = indexedReadState limits b9 |> BinaryGenerated.read_Fidelity_PSG_BoundaryCallbackExtent |> take
    Assert.Equal(ext, a9); Assert.Equal(0, s9.Depth)
    let retainedCb : BoundaryCallbackInvocation =
        { Identity = NodeId 270; Import = NodeId 215; Parameter = 0; Formal = NodeId 213; Scope = NodeId 271
          Contract =
            { Binding = "M.reg"; Parameter = 0
              Signature =
                { Parameters = [| { Name = "x"; Type = BAREWire.Descriptors.TypeRef.Integer(BAREWire.Descriptors.Signedness.Signed, 32); PassBy = BAREWire.Descriptors.PassBy.Value } |]
                  ReturnType = BAREWire.Descriptors.TypeRef.Void
                  CallingConvention = BAREWire.Descriptors.CallConv.CDecl }
              Hypothesis = { Identity = "cb"; Version = "1"; Source = "test" }; Scope = "retained" }
          Signature = { Parameters = [BoundaryScalar.Integer(32, true)]; Result = None; CallingConvention = "CDecl" }
          Extent = BoundaryCallbackExtent.Retained(1, [| BAREWire.Descriptors.RetentionRelease.OwnerRelease { Binding = "M.close"; Parameter = 0 } |])
          Participants = Set.ofList [NodeId 270; NodeId 271; NodeId 215; NodeId 213] }
    let emptyRev = Revision.empty "schema53-full"
    let call53 : BoundaryCall =
        { Site = NodeId 220; Import = NodeId 215; Callee = NodeId 211; Entry = None; Resource = None
          Arguments =
            [ { Actual = NodeId 221; Formal = NodeId 213; Abi = BoundaryScalar.ReadOnlyBytes(NodeId 210)
                Adaptation = None; OptionalEntry = None; BufferAbsence = Some absenceChoice } ]
          ErasedUnitArguments = []; Result = Some(BoundaryScalar.BorrowedBytes(NodeId 230)); ResultAdaptation = None
          Participants = Set.ofList [NodeId 220; NodeId 221]; SourceTypes = Map.empty }
    let fullRev =
        { emptyRev with
            Emission =
                { emptyRev.Emission with
                    Boundary =
                        { emptyRev.Emission.Boundary with
                            Calls = Map.ofList [NodeId 220, call53]
                            CallbackInvocations = Map.ofList [NodeId 270, retainedCb]
                            ReadOnlyBufferDeclarations = Map.ofList [NodeId 210, roDecl]
                            ReadOnlyBufferUses = Map.ofList [(NodeId 220, 0), roUse]
                            BorrowedResultViewDeclarations = Map.ofList [NodeId 230, viewDecl]
                            BorrowedResultViewUses = Map.ofList [NodeId 240, viewUse]
                            BufferAbsences = Map.ofList [NodeId 250, absence]
                            CountedEntryArrays = Map.ofList [NodeId 260, countedEntry] } } }
    let revBytes = indexedEncoded BinaryGenerated.writeRevision fullRev
    let decodedRev, revState = indexedReadState limits revBytes |> BinaryGenerated.readRevision |> take
    Assert.Equal(fullRev, decodedRev)
    Assert.Equal(0, revState.Depth)

[<Fact>]
let ``shared buffer placement view use and FS9220-FS9223 obligation contracts survive binary roundtrip`` () =
    let structLayout : BAREWire.Hardware.StructDescriptor =
        { Name = "AudioFrame"
          Layout =
            { Size = 16
              Alignment = 8
              Fields =
                [| { Name = "left"; Offset = 0; Repr = BAREWire.Hardware.Repr.F32; Count = 1; Access = BAREWire.Hardware.AccessKind.ReadWrite; BitFields = [||]; Documentation = None }
                   { Name = "right"; Offset = 4; Repr = BAREWire.Hardware.Repr.F32; Count = 1; Access = BAREWire.Hardware.AccessKind.ReadWrite; BitFields = [||]; Documentation = None }
                   { Name = "timestamp"; Offset = 8; Repr = BAREWire.Hardware.Repr.U64; Count = 1; Access = BAREWire.Hardware.AccessKind.ReadWrite; BitFields = [||]; Documentation = None } |] }
          MayAlias = false
          FlexibleArray = None
          Documentation = None }
    let space : BAREWire.Platform.MemorySpace =
        { Name = "audio_ring"
          Kind = BAREWire.Platform.MemoryKind.ViewBacked
          Capacity = 65536L
          Alignment = 64
          Granularity = 64
          Growth = BAREWire.Platform.Growth.Fixed
          Access = BAREWire.Platform.Access.ReadWrite
          Base = None
          Notes = ""
          MapKind = ""
          Since = ""
          Until = "" }
    let spaceDesc : BAREWire.Descriptors.MemorySpaceDescriptor =
        { Space = "audio_ring"
          MemoryRegion = BAREWire.Hardware.MemoryRegionKind.SRAM
          Access = "ReadWrite"
          ByteOrder = "little"
          ElementSize = 16
          ElementCount = 1024
          RegionByteExtent = 16384
          RegionAlignment = 64
          RegionLifetimeDepth = 1
          LibraryRetentionDepth = 2 }
    let viewLayout : BAREWire.Descriptors.ViewLayoutDescriptor =
        { Schema = "AudioFrameRing"
          Element = BAREWire.Hardware.Repr.F32
          Alignment = 8
          Access = BAREWire.Hardware.AccessKind.ReadWrite }
    let placement : BAREWire.Platform.SharedBufferPlacement =
        { Name = "audio_ring_frames"
          SpaceDescriptor = spaceDesc
          SpaceOffset = 0L
          StructLayout = structLayout
          ViewLayout = viewLayout
          MeasuredElementSize = 16
          LayoutAlignment = 8
          LayoutByteOrder = "little"
          HasRawPointerFields = false
          HasVerifiedExports = true
          MappedDepth = 1
          FirstUseDepth = 1
          LastUseDepth = 2
          LibraryRetentionEndDepth = 2
          UnmapDepth = 3
          LeakedAtExit = false
          ConcurrentClefMutation = false
          LibraryMutatesBuffer = true
          OverlappingMutableShare = false
          MaxAccessedElementIndex = 1023 }
    let bufferSchema : BAREWire.Platform.BufferSchema =
        { Name = "AudioFrameRing"
          Schema = "AudioFrameRing"
          Capacity = 16384L
          Framing = "unframed"
          Delimiter = 0
          TrimDelimiter = false
          Space = "audio_ring"
          Lifetime = "process"
          Access = BAREWire.Platform.Access.ReadWrite
          Slot = 0 }
    let regionDesc : BAREWire.Descriptors.SharedBufferRegionDescriptor =
        { Placement = "audio_ring_frames"
          Acquire = "Audio.acquireRing"
          Release = Some "Audio.releaseRing"
          Sync = [| "Audio.syncRing" |]
          ForeignUses = [| "Audio.processRing" |] }
    let desc : BAREWire.Platform.PlatformDescription =
        { Id = "test-desc"
          DisplayName = "Test Platform"
          Substrate = "cpu"
          Core = Some (BAREWire.Platform.TargetCore.create "linux" "x86_64" 64 "little" "glibc")
          Spaces = [| space |]
          ProgramLifetime = None
          Surfaces = [||]
          Buffers = [| bufferSchema |]
          Transports = [||]
          Lifecycle = { Clocks = [||]; Resets = [||]; Entry = ""; Teardown = ""; Persistence = BAREWire.Platform.Persistence.Volatile }
          Notes = [||]
          Limits = [||] }
    Assert.Empty(BAREWire.Platform.Check.checkSharedBufferPlacement desc placement)
    let obligations : BAREWire.Platform.Obligation array =
        BAREWire.Platform.Obligations.sharedBufferObligations desc [| placement |]
    Assert.Equal(5, obligations.Length)
    for idx in 0 .. obligations.Length - 1 do
        let ob = obligations[idx]
        let body = ObligationBody.SharedBufferPlacementObligation ob
        let bodyBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_ObligationBody body
        let actualBody, bodyState = indexedReadState limits bodyBytes |> BinaryGenerated.read_Fidelity_PSG_ObligationBody |> take
        Assert.Equal(body, actualBody)
        Assert.Equal(0, bodyState.Depth)
    let placementDecl : BoundarySharedBufferPlacementDeclaration =
        { Identity = NodeId 300
          Declaration = NodeId 301
          SpaceNode = NodeId 302
          BufferSchemaNode = NodeId 303
          RegionDescriptorNode = NodeId 307
          SpaceDescriptorNode = NodeId 304
          StructDescriptorNode = NodeId 305
          ViewDescriptorNode = NodeId 306
          PlatformEndianness = "little"
          Space = space
          BufferSchema = bufferSchema
          RegionDescriptor = regionDesc
          Placement = placement
          Obligations = [ NodeId 310; NodeId 311; NodeId 312; NodeId 313; NodeId 314 ]
          DeclarationFacts = Map.empty
          Participants = ParticipantEvidence.Established [ { Role = ParticipantRole.Site; Node = NodeId 300; Ordinal = 0; Group = NodeId 300 } ] }
    let viewUse : BoundarySharedBufferViewUse =
        { Site = NodeId 324
          PlacementDeclaration = NodeId 300
          RegionAcquisitionCall = NodeId 321
          RegionReleaseCall = Some(NodeId 322)
          SyncCalls = [ NodeId 323 ]
          ForeignUseCalls = [ NodeId 326 ]
          ViewProjections = [ NodeId 324; NodeId 325 ]
          WriteProjections = [ NodeId 327 ]
          AcquisitionOrder = 10
          ReleaseOrder = Some 40
          SyncOrders = [ 20 ]
          ForeignUseOrders = [ 25 ]
          ProjectionOrders = [ 30; 31 ]
          WriteProjectionOrders = [ 35 ]
          ElementType = Build.unitType
          ElementSlot = SettledSlot.InlineBytes(16, 8)
          Copies = 0
          ExtentObligation = NodeId 310
          LayoutObligation = NodeId 311
          LifetimeObligation = NodeId 312
          ExclusivityObligation = NodeId 313
          SpaceExtentObligation = NodeId 314
          Participants = ParticipantEvidence.Established [ { Role = ParticipantRole.Site; Node = NodeId 324; Ordinal = 0; Group = NodeId 324 } ] }
    let declBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundarySharedBufferPlacementDeclaration placementDecl
    let actualDecl, declState = indexedReadState limits declBytes |> BinaryGenerated.read_Fidelity_PSG_BoundarySharedBufferPlacementDeclaration |> take
    Assert.Equal(placementDecl, actualDecl)
    Assert.Equal(0, declState.Depth)
    let useBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_BoundarySharedBufferViewUse viewUse
    let actualUse, useState = indexedReadState limits useBytes |> BinaryGenerated.read_Fidelity_PSG_BoundarySharedBufferViewUse |> take
    Assert.Equal(viewUse, actualUse)
    Assert.Equal(0, useState.Depth)
    let emptyRev = Revision.empty "schema54-shared-buffer"
    let fullRev =
        { emptyRev with
            Emission =
                { emptyRev.Emission with
                    Boundary =
                        { emptyRev.Emission.Boundary with
                            SharedBufferPlacements = Map.ofList [ NodeId 300, placementDecl ]
                            SharedBufferViewUses = Map.ofList [ NodeId 320, viewUse ] } } }
    let revBytes = indexedEncoded BinaryGenerated.writeRevision fullRev
    let decodedRev, revState = indexedReadState limits revBytes |> BinaryGenerated.readRevision |> take
    Assert.Equal(fullRev, decodedRev)
    Assert.Equal(0, revState.Depth)

[<Fact>]
let ``materialized sentinel participant roles and Schema-62 typed region participants round-trip cleanly`` () =
    let sentinelBody = ObligationBody.MaterializedNulSentinel(0, 4, 0, 4, 0uy)
    // Anchor-qualified sentinel participant roles use the actual obligation anchor, never a hardcoded prefix.
    Assert.Empty(ObligationBody.participantRoles sentinelBody)
    let helloRoles = ObligationBody.sentinelParticipantRoles "sentinel_hello"
    Assert.Equal<(string * string) list>(
        [ "storage_entry", "sentinel_hello_entry"
          "terminator_offset", "sentinel_hello_offset"
          "observed_byte", "sentinel_hello_byte" ],
        helloRoles)
    Assert.Equal<string list>(
        ObligationBody.sentinelFields "sentinel_hello" (0, 4, 0, 4, 0uy) |> List.map (fun (name, _, _, _) -> name),
        helloRoles |> List.map snd)
    Assert.Empty(ObligationBody.participantRoles ObligationBody.OmittedNulSentinel)
    Assert.False(ObligationBody.hasSolverScope ObligationBody.OmittedNulSentinel)
    Assert.True(ObligationBody.hasSolverScope sentinelBody)

    let addedRoles =
        [ ParticipantRole.ReadOnlyViewCallee, 118uy
          ParticipantRole.ReadOnlyViewArraySource, 119uy
          ParticipantRole.RegionOwner, 120uy
          ParticipantRole.RegionAllocationSpace, 121uy
          ParticipantRole.RegionStorageSpace, 122uy
          ParticipantRole.RegionHandleOperand, 123uy
          ParticipantRole.RegionCopySource, 124uy
          ParticipantRole.RegionElementCount, 125uy
          ParticipantRole.RegionRetiredValue, 126uy
          ParticipantRole.RegionCopyOwner, 127uy
          ParticipantRole.RegionDeclaration, 128uy
          ParticipantRole.RegionProof, 129uy
          ParticipantRole.RegionRuntimeDescriptor, 130uy
          ParticipantRole.RegionRuntimeAcquire, 131uy
          ParticipantRole.RegionRuntimeRelease, 132uy ]
    let encodeRole = indexedEncoded BinaryGenerated.write_Fidelity_PSG_ParticipantRole
    let decodeRole bytes = BinaryGenerated.read_Fidelity_PSG_ParticipantRole (indexedReadState limits bytes)
    for role, expectedTag in addedRoles do
        let bytes = encodeRole role
        Assert.Equal(expectedTag, bytes[child bytes 0 0])
        let actual, state = decodeRole bytes |> take
        Assert.Equal(role, actual)
        Assert.Equal(0, state.Depth)
    let badRole = encodeRole ParticipantRole.RegionRuntimeRelease
    badRole[child badRole 0 0] <- 133uy
    match decodeRole badRole with
    | Result.Error(BinaryError.Malformed(_, "Unknown Fidelity.PSG.ParticipantRole case")) -> ()
    | other -> failwithf "Expected exact unknown ParticipantRole refusal, got %A" other

    let runtime : MemoryRegionRuntime =
        { Declaration = NodeId 50
          Acquire = NodeId 60
          Release = NodeId 70
          Contract =
            { Space = "region"; EscapeSpace = "heap"; Acquire = "Fidelity.Libc.Memory.mmap"; Release = "Fidelity.Libc.Memory.munmap"
              Address = 0L; Protection = 3L; Flags = 34L; FileDescriptor = -1L; Offset = 0L
              FailureValue = -1L; ReleaseSuccess = 0L; FailureAction = "trap" }
          Participants =
            [ { Node = NodeId 50; Role = ParticipantRole.RegionRuntimeDescriptor; Ordinal = 0; Group = NodeId 50 }
              { Node = NodeId 60; Role = ParticipantRole.RegionRuntimeAcquire; Ordinal = 0; Group = NodeId 60 }
              { Node = NodeId 70; Role = ParticipantRole.RegionRuntimeRelease; Ordinal = 0; Group = NodeId 70 } ] }
    let regionWitness : MemoryRegionWitness =
        { Site = NodeId 10; Region = NodeId 10; Kind = MemoryRegionKind.Create
          Operand = None; Source = None; Count = None
          Element = SettledSlot.Integer(8, None); ElementBytes = 1; Length = 64; Offset = 0L
          Capacity = 64L; Alignment = 8; Space = NodeId 40
          Runtime = Some runtime; CopyOwner = None; Declarations = Map.empty; Obligations = [ NodeId 80; NodeId 81 ]
          Participants =
            [ { Node = NodeId 10; Role = ParticipantRole.Site; Ordinal = 0; Group = NodeId 10 }
              { Node = NodeId 10; Role = ParticipantRole.RegionOwner; Ordinal = 0; Group = NodeId 10 }
              { Node = NodeId 40; Role = ParticipantRole.RegionAllocationSpace; Ordinal = 0; Group = NodeId 10 }
              { Node = NodeId 40; Role = ParticipantRole.RegionStorageSpace; Ordinal = 0; Group = NodeId 10 }
              { Node = NodeId 80; Role = ParticipantRole.RegionProof; Ordinal = 0; Group = NodeId 10 }
              { Node = NodeId 81; Role = ParticipantRole.RegionProof; Ordinal = 1; Group = NodeId 10 } ] }
    let viewWitness : MemoryReadOnlyArrayViewWitness =
        { Site = NodeId 20; Source = NodeId 22
          SourceCarrier = ValueRepresentation.Buffer(Some 4, ValueRepresentation.Scalar(SettledSlot.Integer(8, None)))
          ResultCarrier = ValueRepresentation.Buffer(None, ValueRepresentation.Scalar(SettledSlot.Integer(8, None)))
          Participants =
            [ { Node = NodeId 20; Role = ParticipantRole.Site; Ordinal = 0; Group = NodeId 20 }
              { Node = NodeId 21; Role = ParticipantRole.ReadOnlyViewCallee; Ordinal = 0; Group = NodeId 20 }
              { Node = NodeId 22; Role = ParticipantRole.ReadOnlyViewArraySource; Ordinal = 0; Group = NodeId 20 } ] }
    let runtimeBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_MemoryRegionRuntime runtime
    let actualRuntime, runtimeState = indexedReadState limits runtimeBytes |> BinaryGenerated.read_Fidelity_PSG_MemoryRegionRuntime |> take
    Assert.Equal(runtime, actualRuntime)
    Assert.Equal(0, runtimeState.Depth)
    let regionBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_MemoryRegionWitness regionWitness
    let actualRegion, regionState = indexedReadState limits regionBytes |> BinaryGenerated.read_Fidelity_PSG_MemoryRegionWitness |> take
    Assert.Equal(regionWitness, actualRegion)
    Assert.Equal(0, regionState.Depth)
    let viewBytes = indexedEncoded BinaryGenerated.write_Fidelity_PSG_MemoryReadOnlyArrayViewWitness viewWitness
    let actualView, viewState = indexedReadState limits viewBytes |> BinaryGenerated.read_Fidelity_PSG_MemoryReadOnlyArrayViewWitness |> take
    Assert.Equal(viewWitness, actualView)
    Assert.Equal(0, viewState.Depth)

[<Fact>]
let ``parseSentinelSmtBlock parses flat source and MLIR let blocks and rejects structural tampering`` () =
    let anchor = "sentinel_hello"
    let obs = 0, 5, 0, 5, 0uy
    let decls, premises, expected = ObligationBody.sentinelTerms anchor obs
    let flatBlock =
        String.concat "\n" (
            [ "; source sentinel block"
              "(set-logic QF_BV)"
              sprintf "(declare-const %s Bool)" anchor ]
            @ decls
            @ premises
            @ [ sprintf "(assert (= %s (and %s)))" anchor (String.concat " " expected)
                sprintf "(assert (not %s))" anchor
                "(check-sat)"
                "(reset)" ])
    let parsedFlat = ObligationBody.parseSentinelSmtBlock anchor obs flatBlock |> take
    Assert.Equal<string list>(expected, parsedFlat.Clauses)
    Assert.True(parsedFlat.MatchesExpected)

    let mlirLetBlock =
        String.concat "\n" (
            [ "; mlir-translate --export-smtlib block"
              "(set-logic QF_BV)"
              sprintf "(declare-const %s Bool)" anchor ]
            @ decls
            @ [ sprintf "(assert (let ((tmp (= %s_entry #x00000000))) tmp))" anchor
                sprintf "(assert (let ((tmp (= %s_offset #x00000005))) tmp))" anchor
                sprintf "(assert (let ((tmp (= %s_byte #x00))) tmp))" anchor
                sprintf "(assert (let ((tmp (= %s_entry #x00000000)))\n  (let ((tmp_0 (= %s_offset #x00000005)))\n    (let ((tmp_1 (= %s_byte #x00)))\n      (let ((tmp_2 (and tmp tmp_0 tmp_1)))\n        (let ((tmp_3 (= %s tmp_2)))\n          tmp_3))))))" anchor anchor anchor anchor
                sprintf "(assert (let ((tmp (not %s))) tmp))" anchor
                "(check-sat)"
                "(reset)" ])
    let parsedMlir = ObligationBody.parseSentinelSmtBlock anchor obs mlirLetBlock |> take
    Assert.Equal<string list>(expected, parsedMlir.Clauses)
    Assert.True(parsedMlir.MatchesExpected)

    // Reflexive and single-clause conclusions parse cleanly with MatchesExpected = false for downstream relevance/non-vacuity guards.
    let reflexiveClause = sprintf "(= %s_byte %s_byte)" anchor anchor
    let reflexiveBlock =
        String.concat "\n" (
            [ "(set-logic QF_BV)"; sprintf "(declare-const %s Bool)" anchor ]
            @ decls @ premises
            @ [ sprintf "(assert (= %s (and %s %s %s)))" anchor expected[0] expected[1] reflexiveClause
                sprintf "(assert (not %s))" anchor; "(check-sat)"; "(reset)" ])
    let parsedReflexive = ObligationBody.parseSentinelSmtBlock anchor obs reflexiveBlock |> take
    Assert.Equal<string list>([ expected[0]; expected[1]; reflexiveClause ], parsedReflexive.Clauses)
    Assert.False(parsedReflexive.MatchesExpected)

    let singleClauseBlock =
        String.concat "\n" (
            [ "(set-logic QF_BV)"; sprintf "(declare-const %s Bool)" anchor ]
            @ decls @ premises
            @ [ sprintf "(assert (= %s %s))" anchor expected[2]
                sprintf "(assert (not %s))" anchor; "(check-sat)"; "(reset)" ])
    let parsedSingle = ObligationBody.parseSentinelSmtBlock anchor obs singleClauseBlock |> take
    Assert.Equal<string list>([ expected[2] ], parsedSingle.Clauses)
    Assert.False(parsedSingle.MatchesExpected)
    Assert.Equal<string list>([ anchor + "_entry"; anchor + "_offset" ], ObligationBody.sentinelMissingVariables anchor obs parsedSingle.Clauses)

    // Exact refusals on tampered logic, premise, inventory, parentheses, empty conjunction, or nested let.
    let invalidBlocks =
        [ flatBlock.Replace("(set-logic QF_BV)", "(set-logic QF_LIA)")
          flatBlock.Replace(sprintf "(assert (= %s_byte #x00))" anchor, sprintf "(assert (= %s_byte #x41))" anchor)
          flatBlock.Replace("(reset)", "")
          flatBlock + "\n(declare-const extra Bool)"
          flatBlock + "\n("
          flatBlock.Replace(sprintf "(and %s)" (String.concat " " expected), "(and)")
          flatBlock.Replace(sprintf "(assert (not %s))" anchor, "(assert (not other_anchor))")
          flatBlock.Replace(sprintf "(assert (= %s_byte #x00))" anchor, "(assert (let () true))") ]
    for bad in invalidBlocks do
        match ObligationBody.parseSentinelSmtBlock anchor obs bad with
        | Result.Error _ -> ()
        | Result.Ok parsed -> failwithf "Expected sentinel block refusal, got %A" parsed

[<Fact>]
let ``the extracted literal sentinel proof agrees with the published obligation surface`` () =
    let anchor = "sentinel_extract"
    let observation = 3, 11, 4, 10, 0x41uy

    Assert.Equal<(string * int * int64 * int64) list>(
        LiteralSentinelProof.sentinelFields anchor observation,
        ObligationBody.sentinelFields anchor observation)
    Assert.Equal<(string list * string list * string list)>(
        LiteralSentinelProof.sentinelTerms anchor observation,
        ObligationBody.sentinelTerms anchor observation)
    Assert.Equal<string>(
        LiteralSentinelProof.sentinelPremisesQuery anchor observation,
        ObligationBody.sentinelPremisesQuery anchor observation)
    Assert.Equal<(int * string * string) list>(
        LiteralSentinelProof.sentinelClauseQueries anchor observation,
        ObligationBody.sentinelClauseQueries anchor observation)
    Assert.Equal<(string * string) list>(
        LiteralSentinelProof.sentinelParticipantRoles anchor,
        ObligationBody.sentinelParticipantRoles anchor)

    // The published participant roles carry exactly the declared formula variables,
    // so the role-wired relevance helper reports the same names as the fields.
    Assert.Equal<string list>(
        LiteralSentinelProof.sentinelRoleVariables anchor,
        LiteralSentinelProof.sentinelFields anchor observation |> List.map (fun (name, _, _, _) -> name))
    Assert.Equal<string list>(
        ObligationBody.sentinelMissingVariables anchor observation ["(= anchor_entry anchor_entry)"],
        LiteralSentinelProof.sentinelMissingVariables anchor observation ["(= anchor_entry anchor_entry)"])

    let decls, premises, expected = LiteralSentinelProof.sentinelTerms anchor observation
    let block =
        String.concat "\n" (
            [ "; materialized sentinel block"
              "(set-logic QF_BV)"
              sprintf "(declare-const %s Bool)" anchor ]
            @ decls
            @ premises
            @ [ sprintf "(assert (= %s (and %s)))" anchor (String.concat " " expected)
                sprintf "(assert (not %s))" anchor
                "(check-sat)"
                "(reset)" ])
    let accepted, acceptedViaBody =
        LiteralSentinelProof.parseSentinelSmtBlock anchor observation block,
        ObligationBody.parseSentinelSmtBlock anchor observation block
    match accepted, acceptedViaBody with
    | Result.Ok parsed, Result.Ok viaBody ->
        Assert.Equal<string list>(parsed.Clauses, viaBody.Clauses)
        Assert.Equal<bool>(parsed.MatchesExpected, viaBody.MatchesExpected)
    | _ -> failwith "Both surfaces must accept a complete sentinel block."

    // Fault injection: moving (check-sat) before assertions changes solver semantics from UNSAT to SAT
    // and must be refused with the exact framing-order error.
    let prematureCheckSatBlock =
        String.concat "\n" (
            [ "; tampered execution order"
              "(set-logic QF_BV)"
              sprintf "(declare-const %s Bool)" anchor ]
            @ decls
            @ [ "(check-sat)" ]
            @ premises
            @ [ sprintf "(assert (= %s (and %s)))" anchor (String.concat " " expected)
                sprintf "(assert (not %s))" anchor
                "(reset)" ])
    match LiteralSentinelProof.parseSentinelSmtBlock anchor observation prematureCheckSatBlock,
          ObligationBody.parseSentinelSmtBlock anchor observation prematureCheckSatBlock with
    | Result.Error r1, Result.Error r2 ->
        Assert.Equal<string>(r1, r2)
        Assert.Contains("inventory differs", r1)
    | other -> failwithf "Expected premature (check-sat) block to be refused, got %A" other

    let missingResetAfterAssert =
        String.concat "\n" (
            [ "(set-logic QF_BV)"
              sprintf "(declare-const %s Bool)" anchor ]
            @ decls
            @ premises
            @ [ sprintf "(assert (= %s (and %s)))" anchor (String.concat " " expected)
                sprintf "(assert (not %s))" anchor
                "(reset)"
                "(check-sat)" ])
    match LiteralSentinelProof.parseSentinelSmtBlock anchor observation missingResetAfterAssert,
          ObligationBody.parseSentinelSmtBlock anchor observation missingResetAfterAssert with
    | Result.Error r1, Result.Error r2 ->
        Assert.Equal<string>(r1, r2)
        Assert.Contains("conclude with (check-sat) followed by (reset)", r1)
    | other -> failwithf "Expected swapped (reset)/(check-sat) block to be refused, got %A" other

    // Fault injection: every tampered block is refused identically with its exact reason.
    let tampered =
        [ block.Replace("(set-logic QF_BV)", "(set-logic QF_LIA)"), "inventory differs"
          block.Replace(sprintf "(declare-const %s_entry (_ BitVec 32))" anchor, sprintf "(declare-const %s_shadow (_ BitVec 32))" anchor), "inventory differs"
          block.Replace(sprintf "(assert (= %s_byte #x41))" anchor, sprintf "(assert (= %s_byte #x00))" anchor), "premises differ"
          block.Replace("(reset)", ""), "conclude with (check-sat) followed by (reset)"
          block + "\n(", "Unbalanced parentheses" ]
    for bad, expectedFragment in tampered do
        match LiteralSentinelProof.parseSentinelSmtBlock anchor observation bad,
              ObligationBody.parseSentinelSmtBlock anchor observation bad with
        | Result.Error reason, Result.Error reasonViaBody ->
            Assert.Equal<string>(reason, reasonViaBody)
            Assert.Contains(expectedFragment, reason)
        | _ -> failwithf "Expected an exact refusal for a tampered sentinel block: %A" bad

[<Fact>]
let ``interleaved MLIR-exported sentinel blocks parse while use-before-declare and duplicate declarations refuse (#43)`` () =
    let anchor = "sentinel_hello_world"
    let observation = 0, 12, 0, 12, 0uy
    let decls, _, expected = LiteralSentinelProof.sentinelTerms anchor observation

    // Positive control: real Alex SMTTransfer + mlir-translate --export-smtlib interleaved declare/assert shape with let wrappers.
    let interleavedMlirBlock =
        String.concat "\n"
            [ "; mlir-translate --export-smtlib interleaved form"
              "(set-logic QF_BV)"
              sprintf "(declare-const %s Bool)" anchor
              decls[0]
              sprintf "(assert (let ((tmp (= %s_entry #x00000000))) tmp))" anchor
              decls[1]
              sprintf "(assert (let ((tmp (= %s_offset #x0000000c))) tmp))" anchor
              decls[2]
              sprintf "(assert (let ((tmp (= %s_byte #x00))) tmp))" anchor
              sprintf "(assert (let ((tmp (= %s_entry #x00000000)))\n  (let ((tmp_0 (= %s_offset #x0000000c)))\n    (let ((tmp_1 (= %s_byte #x00)))\n      (let ((tmp_2 (and tmp tmp_0 tmp_1)))\n        (let ((tmp_3 (= %s tmp_2)))\n          tmp_3))))))" anchor anchor anchor anchor
              sprintf "(assert (let ((tmp (not %s))) tmp))" anchor
              "(check-sat)"
              "(reset)" ]

    match LiteralSentinelProof.parseSentinelSmtBlock anchor observation interleavedMlirBlock,
          ObligationBody.parseSentinelSmtBlock anchor observation interleavedMlirBlock with
    | Result.Ok parsed, Result.Ok viaBody ->
        Assert.Equal<string list>(expected, parsed.Clauses)
        Assert.Equal<string list>(expected, viaBody.Clauses)
        Assert.True(parsed.MatchesExpected)
        Assert.True(viaBody.MatchesExpected)
    | other -> failwithf "Expected interleaved MLIR sentinel block to parse cleanly, got %A" other

    // Exact-reason negative 1 (fault injection): assertion referencing _offset before its declaration must fail closed.
    let useBeforeDeclare =
        String.concat "\n"
            [ "(set-logic QF_BV)"
              sprintf "(declare-const %s Bool)" anchor
              decls[0]
              sprintf "(assert (= %s_entry #x00000000))" anchor
              sprintf "(assert (= %s_offset #x0000000c))" anchor
              decls[1]
              decls[2]
              sprintf "(assert (= %s_byte #x00))" anchor
              sprintf "(assert (= %s (and %s)))" anchor (String.concat " " expected)
              sprintf "(assert (not %s))" anchor
              "(check-sat)"
              "(reset)" ]
    match LiteralSentinelProof.parseSentinelSmtBlock anchor observation useBeforeDeclare with
    | Result.Error reason ->
        Assert.Contains(sprintf "'%s_offset'" anchor, reason)
        Assert.Contains("before its declaration", reason)
    | Result.Ok parsed -> failwithf "Expected use-before-declare refusal, got %A" parsed

    // Exact-reason negative 1b (fault injection): unused let binding referencing _offset before its declaration must still refuse.
    let unusedLetUseBeforeDeclare =
        String.concat "\n"
            [ "(set-logic QF_BV)"
              sprintf "(declare-const %s Bool)" anchor
              decls[0]
              sprintf "(assert (let ((junk %s_offset)) (= %s_entry #x00000000)))" anchor anchor
              decls[1]
              sprintf "(assert (= %s_offset #x0000000c))" anchor
              decls[2]
              sprintf "(assert (= %s_byte #x00))" anchor
              sprintf "(assert (= %s (and %s)))" anchor (String.concat " " expected)
              sprintf "(assert (not %s))" anchor
              "(check-sat)"
              "(reset)" ]
    match LiteralSentinelProof.parseSentinelSmtBlock anchor observation unusedLetUseBeforeDeclare with
    | Result.Error reason ->
        Assert.Contains(sprintf "'%s_offset'" anchor, reason)
        Assert.Contains("before its declaration", reason)
    | Result.Ok parsed -> failwithf "Expected unused-let use-before-declare refusal, got %A" parsed

    // Exact-reason negative 2: duplicate declaration in interleaved body must refuse with inventory error.
    let duplicateDecl =
        String.concat "\n"
            [ "(set-logic QF_BV)"
              sprintf "(declare-const %s Bool)" anchor
              decls[0]
              sprintf "(assert (= %s_entry #x00000000))" anchor
              decls[0]
              decls[1]
              sprintf "(assert (= %s_offset #x0000000c))" anchor
              decls[2]
              sprintf "(assert (= %s_byte #x00))" anchor
              sprintf "(assert (= %s (and %s)))" anchor (String.concat " " expected)
              sprintf "(assert (not %s))" anchor
              "(check-sat)"
              "(reset)" ]
    match LiteralSentinelProof.parseSentinelSmtBlock anchor observation duplicateDecl with
    | Result.Error reason -> Assert.Contains("inventory differs", reason)
    | Result.Ok parsed -> failwithf "Expected duplicate declaration refusal, got %A" parsed

    // Exact-reason negative 3: declaration after (check-sat) must refuse with trailing framing error.
    let declAfterCheckSat =
        interleavedMlirBlock.Replace("(check-sat)\n(reset)", sprintf "(check-sat)\n%s\n(reset)" decls[2])
    match LiteralSentinelProof.parseSentinelSmtBlock anchor observation declAfterCheckSat with
    | Result.Error reason -> Assert.Contains("conclude with (check-sat) followed by (reset)", reason)
    | Result.Ok parsed -> failwithf "Expected declaration-after-check-sat refusal, got %A" parsed
