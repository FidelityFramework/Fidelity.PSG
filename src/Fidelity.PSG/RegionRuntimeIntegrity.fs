namespace Fidelity.PSG

/// Region runtime and allocation-placement integrity, held apart from the
/// monolithic revision sweep. Every reader here consumes stored declaration
/// facts and answers with an option or a closed set; no placement, lifetime or
/// capacity is invented. The revision-level context is settled once, so a memory
/// row is checked against that context instead of re-deriving it per row.
module internal RegionRuntimeIntegrity =

    /// Fields a region runtime descriptor may name. Any other field set is not a
    /// region descriptor and is refused by the guards below.
    let regionDescriptorFields : Set<string> =
        Set.ofList
            [ "Space"; "EscapeSpace"; "Acquire"; "Release"; "FailureAction"
              "Address"; "Protection"; "Flags"; "FileDescriptor"; "Offset"; "FailureValue"; "ReleaseSuccess" ]

    /// Resolve a declaration fact through references, quotations, annotations and
    /// immutable bindings. Applications are returned as they stand so callers
    /// (contract integers, capacities, strings) never silently drop a numeric
    /// conversion or operator. A repeated identity or cycle stops the walk.
    let rec factValueWithId
        (facts: Map<NodeId, BoundaryDeclarationFact>)
        (seen: Set<NodeId>)
        (id: NodeId)
        : (NodeId * BoundaryDeclarationFact * Set<NodeId>) option =
        if Set.contains id seen then None else
        let seen = Set.add id seen
        match facts.TryFind id with
        | Some { Form = ("reference" | "annotation" | "quotation"); References = [ next ] } ->
            factValueWithId facts seen next
        | Some { Form = "binding"; Numbers = [ zero; _ ]; References = [ next ] } when zero = 0I ->
            factValueWithId facts seen next
        | Some fact -> Some(id, fact, seen)
        | None -> None

    let private isKnownType = function
        | TypeIdentity.Error _ -> false
        | _ -> true

    /// Resolve an allocation placement record directly or through at most one
    /// typed identity `Convert` application whose callee is `["Convert"; op]`
    /// and whose settled `SourceType` matches the inner record's non-error type.
    /// Nested conversions, untyped/error conversions, and non-identity conversions
    /// are refused.
    let private placementRecordWithId
        (facts: Map<NodeId, BoundaryDeclarationFact>)
        (id: NodeId)
        : (NodeId * BoundaryDeclarationFact * Set<NodeId>) option =
        match factValueWithId facts Set.empty id with
        | Some (appId, { Form = "application"; Numbers = []; References = [ callee; argument ]; SourceType = appType }, seen)
            when isKnownType appType ->
            match factValueWithId facts seen callee with
            | Some (_, { Form = "intrinsic"; Text = [ "Convert"; op ]; Numbers = []; References = [] }, _)
                when op <> "" ->
                match factValueWithId facts seen argument with
                | Some (innerId, innerFact, innerSeen)
                    when innerFact.Form = "record"
                         && isKnownType innerFact.SourceType
                         && innerFact.SourceType = appType ->
                    Some (innerId, innerFact, Set.add appId innerSeen)
                | _ -> None
            | _ -> None
        | Some (nodeId, fact, seen) when fact.Form = "record" ->
            Some (nodeId, fact, seen)
        | _ -> None

    let declarationValue
        (facts: Map<NodeId, BoundaryDeclarationFact>)
        (seen: Set<NodeId>)
        (id: NodeId)
        : BoundaryDeclarationFact option =
        factValueWithId facts seen id |> Option.map (fun (_, fact, _) -> fact)

    let descriptorFieldString
        (facts: Map<NodeId, BoundaryDeclarationFact>)
        (fields: (string * NodeId) list)
        (fieldName: string)
        : string option =
        fields |> List.tryPick (fun (key, id) ->
            if key <> fieldName then None
            else
                match factValueWithId facts Set.empty id with
                | Some (_, { Form = "string"; Text = [ text ]; Numbers = []; References = [] }, _) -> Some text
                | _ -> None)

    let declaredDescriptorSpace
        (facts: Map<NodeId, BoundaryDeclarationFact>)
        (fact: BoundaryDeclarationFact)
        : string option =
        if fact.Form = "record" && fact.Numbers.IsEmpty && fact.Text.Length = fact.References.Length
           && regionDescriptorFields.IsSubsetOf(Set.ofList fact.Text) then
            descriptorFieldString facts (List.zip fact.Text fact.References) "Space"
        else None

    let declaredDescriptorContract
        (facts: Map<NodeId, BoundaryDeclarationFact>)
        (fact: BoundaryDeclarationFact)
        : (string * string * string) option =
        if fact.Form = "record" && fact.Numbers.IsEmpty && fact.Text.Length = fact.References.Length
           && regionDescriptorFields.IsSubsetOf(Set.ofList fact.Text) then
            let fields = List.zip fact.Text fact.References
            match descriptorFieldString facts fields "Space",
                  descriptorFieldString facts fields "Acquire",
                  descriptorFieldString facts fields "Release" with
            | Some spaceName, Some acquireName, Some releaseName -> Some (spaceName, acquireName, releaseName)
            | _ -> None
        else None

    let importQualifiedName (revision: Revision) (imported: BoundaryImport) : string option =
        let bindingName =
            match imported.DeclarationFacts.TryFind imported.Binding with
            | Some { Form = "binding"; Text = [ name ] } -> Some name
            | _ ->
                match revision.Nodes.TryFind imported.Binding with
                | Some { Kind = SemanticKind.Binding(name, _, _, _) } -> Some name
                | _ -> None
        match revision.SourceReadings.ContextHeaders.TryFind imported.Scope, bindingName with
        | Some header, Some name ->
            Some (match header.Name with "" -> name | prefix -> prefix + "." + name)
        | _ -> None

    /// Qualified import names indexed by declaration identity, settled once.
    let importNameIndex (revision: Revision) : Map<NodeId, string> =
        revision.Emission.Boundary.Imports.Values
        |> Seq.choose (fun imported ->
            importQualifiedName revision imported |> Option.map (fun name -> imported.Identity, name))
        |> Map.ofSeq

    /// Spaces named by a held region runtime contract anywhere in this revision.
    let runtimeSpaces (revision: Revision) : Set<string> =
        revision.Emission.Memory.Operations.Values
        |> Seq.choose (function
            | MemoryWitnessOperation.Region row -> row.Runtime |> Option.map (fun runtime -> runtime.Contract.Space)
            | _ -> None)
        |> Set.ofSeq

    /// Spaces whose acquire and release roles are independently delivered by
    /// held qualified import declarations (including ambiguous duplicate names,
    /// which still corroborate so duplicates can never weaken withdrawal refusal).
    /// Settled once per revision so each row asks a set membership question.
    let importCorroboratedSpaces (revision: Revision) (names: Map<NodeId, string>) : Set<string> =
        let byName =
            names
            |> Map.fold (fun acc id name ->
                let existing = Map.tryFind name acc |> Option.defaultValue []
                Map.add name (id :: existing) acc) Map.empty
        revision.Emission.Boundary.Imports.Values
        |> Seq.fold (fun acc imported ->
            imported.DeclarationFacts.Values
            |> Seq.fold (fun inner fact ->
                match declaredDescriptorContract imported.DeclarationFacts fact with
                | Some (spaceName, acquireName, releaseName) ->
                    let acquireIds = Map.tryFind acquireName byName |> Option.defaultValue []
                    let releaseIds = Map.tryFind releaseName byName |> Option.defaultValue []
                    let hasDistinctPair =
                        acquireIds |> List.exists (fun a -> releaseIds |> List.exists (fun r -> a <> r))
                    if hasDistinctPair then Set.add spaceName inner else inner
                | _ -> inner) acc) Set.empty

    type RegionContext = {
        RuntimeSpaces: Set<string>
        ImportNames: Map<NodeId, string>
        CorroboratedSpaces: Set<string>
    }

    let context (revision: Revision) : RegionContext =
        let names = importNameIndex revision
        { RuntimeSpaces = runtimeSpaces revision
          ImportNames = names
          CorroboratedSpaces = importCorroboratedSpaces revision names }

    /// The allocation placement space of one region allocation. A plain complete
    /// record and a complete record with a copy base are admitted, reached directly
    /// or through at most one typed identity conversion. A partial record, a duplicate
    /// field name, a copy base of another type or field set, a cycle, or any other
    /// shape yields no placement and is refused by the caller.
    let placementSpace
        (facts: Map<NodeId, BoundaryDeclarationFact>)
        (owner: RegionAllocation option)
        : string option =
        owner |> Option.bind (fun owner ->
            match placementRecordWithId facts owner.SpacePlacement with
            | Some (_, placement, visited)
                when placement.Form = "record" && placement.Numbers.IsEmpty
                     && placement.References.Length >= placement.Text.Length
                     && (Set.ofList placement.Text).Count = placement.Text.Length ->
                let knownType = isKnownType placement.SourceType
                let prefix = List.take placement.Text.Length placement.References
                let tail = List.skip placement.Text.Length placement.References
                let shapeOk =
                    match tail with
                    | [] -> true
                    | [ copySource ] ->
                        match factValueWithId facts visited copySource with
                        | Some (_, baseFact, _) ->
                            knownType
                            && baseFact.Form = "record"
                            && baseFact.Numbers.IsEmpty
                            && baseFact.References.Length = baseFact.Text.Length
                            && (Set.ofList baseFact.Text).Count = baseFact.Text.Length
                            && baseFact.SourceType = placement.SourceType
                            && Set.ofList baseFact.Text = Set.ofList placement.Text
                        | None -> false
                    | _ -> false
                if not shapeOk then None
                else
                    match List.zip placement.Text prefix |> List.filter (fun (name, _) -> name = "Name") with
                    | [ ("Name", nameId) ] ->
                        match factValueWithId facts visited nameId with
                        | Some (_, { Form = "string"; Text = [ spaceName ]; Numbers = []; References = [] }, _) ->
                            Some spaceName
                        | _ -> None
                    | _ -> None
            | _ -> None)

    /// A withdrawn runtime is corroborated when the same space is declared in this
    /// row, held by a sibling region runtime, or independently delivered by a
    /// qualified import pair.
    let withdrawnRuntimeCorroborated
        (context: RegionContext)
        (facts: Map<NodeId, BoundaryDeclarationFact>)
        (placedSpace: string)
        : bool =
        facts |> Map.exists (fun _ fact -> declaredDescriptorSpace facts fact = Some placedSpace)
        || Set.contains placedSpace context.RuntimeSpaces
        || Set.contains placedSpace context.CorroboratedSpaces
