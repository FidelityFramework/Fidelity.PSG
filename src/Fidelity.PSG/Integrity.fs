namespace Fidelity.PSG

/// One structural defect of a revision.
type IntegrityViolation = {
    /// The part of the revision that holds the defect.
    Part: string
    /// The identity concerned, where the defect concerns one.
    Node: NodeId option
    Reason: string
}

/// The structural rules of a revision. They concern the revision as data: each
/// executable reference has its live body, each typed reference has its owning row,
/// every row that refers to another table
/// finds its row there, two tables that hold the same fact hold the same rows, and
/// its header names this contract. They state nothing about the program. A reader that receives a revision from another
/// process applies them before it reads anything else.
module Integrity =

    let private rows (table: Map<NodeId, 'value>) : Set<NodeId> =
        table |> Map.toList |> List.map fst |> Set.ofList

    let private boundaryRecordFields (facts: Map<NodeId, BoundaryDeclarationFact>) id =
        facts.TryFind id |> Option.bind (fun row ->
            if row.Form="record" && row.Text.Length=row.References.Length && row.References=row.Children then
                Some(Map.ofList(List.zip row.Text row.References)) else None)

    let private factCase (facts: Map<NodeId, BoundaryDeclarationFact>) name id =
        facts.TryFind id |> Option.bind (fun fact ->
            if (fact.Form = "case" || fact.Form = "settled-case") && fact.Text = [name] && fact.References = fact.Children then Some fact.References else None)

    let private descriptorParamRefs (facts: Map<NodeId, BoundaryDeclarationFact>) (descriptorId: NodeId) =
        boundaryRecordFields facts descriptorId
        |> Option.bind (Map.tryFind "Parameters")
        |> Option.bind facts.TryFind
        |> Option.filter (fun fact -> fact.Form = "array" && fact.References = fact.Children && not fact.References.IsEmpty)
        |> Option.map _.References

    let private isFixedParam (facts: Map<NodeId, BoundaryDeclarationFact>) (paramId: NodeId) =
        boundaryRecordFields facts paramId
        |> Option.bind (Map.tryFind "PassBy")
        |> Option.bind (factCase facts "Fixed")
        |> Option.isSome

    let private nonFixedFormalIndex (facts: Map<NodeId, BoundaryDeclarationFact>) (descriptorId: NodeId) (nativeOrdinal: int) =
        descriptorParamRefs facts descriptorId
        |> Option.bind (fun paramRefs ->
            paramRefs
            |> List.indexed
            |> List.filter (fun (_, p) -> not (isFixedParam facts p))
            |> List.tryFindIndex (fun (idx, _) -> idx = nativeOrdinal))

    let private absenceAccountCurrent (boundary:BoundaryEmissionProjection) (row:BoundaryCallbackAbsence) =
        let facts=row.DeclarationFacts
        let field record name =
            facts.TryFind record |> Option.bind(fun fact ->
                if fact.Form="record" && fact.Text.Length=fact.References.Length && fact.Children=fact.References && fact.Numbers.IsEmpty then
                    List.zip fact.Text fact.References |> List.filter(fst >> (=) name) |> function [_,id]->Some id | _->None
                else None)
        let pathCurrent (path:NodeId list) =
            not path.IsEmpty && (path |> List.forall facts.ContainsKey) &&
            (path |> List.pairwise |> List.forall(fun(before,after)->
                match facts.TryFind before with
                | Some fact when fact.Form="quotation" || fact.Form="annotation" || fact.Form="reference" || fact.Form="binding" ->
                    fact.References=[after] && (fact.Form<>"binding" || fact.Numbers=[0I;0I])
                | _ -> false))
        let roles=[CallbackAbsenceInputRole.Binding;CallbackAbsenceInputRole.Parameter;CallbackAbsenceInputRole.Hypothesis
                   CallbackAbsenceInputRole.HypothesisIdentity;CallbackAbsenceInputRole.HypothesisVersion;CallbackAbsenceInputRole.HypothesisSource]
        let inputs=Map.ofList row.Inputs
        let hypothesis=field row.Record "Hypothesis"
        let root role =
            match role with
            | CallbackAbsenceInputRole.Binding -> field row.Record "Binding"
            | CallbackAbsenceInputRole.Parameter -> field row.Record "Parameter"
            | CallbackAbsenceInputRole.Hypothesis -> hypothesis
            | CallbackAbsenceInputRole.HypothesisIdentity -> hypothesis |> Option.bind(fun id->field id "Identity")
            | CallbackAbsenceInputRole.HypothesisVersion -> hypothesis |> Option.bind(fun id->field id "Version")
            | CallbackAbsenceInputRole.HypothesisSource -> hypothesis |> Option.bind(fun id->field id "Source")
        let literal role form texts numbers =
            inputs.TryFind role |> Option.bind List.tryLast |> Option.bind facts.TryFind
            |> Option.exists(fun fact -> fact.Form=form && fact.Text=texts && fact.Numbers=numbers && fact.References.IsEmpty && fact.Children.IsEmpty)
        let nominal=facts.TryFind row.Record |> Option.exists(fun fact ->
            match fact.SourceType with
            | TypeIdentity.Application(constructor,[]) -> constructor.Declaration.Module=["BAREWire";"Descriptors"] && constructor.Declaration.Name="Descriptors.CallbackAbsenceContract" && constructor.Parameters=[] && constructor.NativeKind=None
            | _ -> false)
        let immutable=facts.TryFind row.DescriptorBinding |> Option.exists(fun fact ->
            fact.Form="binding" && fact.Numbers=[0I;0I] && fact.Children=(row.SourcePath |> List.tryHead |> Option.toList))
        let quote=facts.TryFind row.Quote |> Option.exists(fun fact -> fact.Form="quotation")
        let receiver=
            match boundary.Imports.TryFind row.Import,boundary.CallbackInvocations.TryFind row.Invocation with
            | Some imported,Some invocation ->
                (nonFixedFormalIndex imported.DeclarationFacts imported.Identity row.Parameter
                 |> Option.bind (fun fi -> List.tryItem fi imported.Parameters)) = Some(row.Formal,BoundaryScalar.Entry row.Invocation) &&
                invocation.Import=row.Import && invocation.Parameter=row.Parameter && invocation.Formal=row.Formal &&
                (match invocation.Extent with BoundaryCallbackExtent.DuringCall | BoundaryCallbackExtent.Retained _ -> true | BoundaryCallbackExtent.ProcessExit _ -> false) &&
                invocation.Contract.Binding=row.Contract.Binding && row.Contract.Parameter=row.Parameter && invocation.Contract.Hypothesis.Identity<>row.Contract.Hypothesis.Identity &&
                (match imported.SourceTypes.TryFind row.Formal with Some(TypeIdentity.Application(option,[TypeIdentity.Application(entry,[_])])) -> option.Declaration.Module=[] && option.Declaration.Name="option" && entry.NativeKind=Some NTUKind.NTUfnptr | _->false)
            | _ -> false
        let rec closure seen pending =
            match pending with
            | [] -> Some seen
            | id::rest when Set.contains id seen -> closure seen rest
            | id::rest -> facts.TryFind id |> Option.bind(fun fact->closure (Set.add id seen) (fact.References @ fact.Children @ rest))
        nominal && immutable && quote && receiver && pathCurrent row.SourcePath && List.tryLast row.SourcePath=Some row.Record && List.contains row.Quote row.SourcePath &&
        List.map fst row.Inputs=roles &&
        (row.Inputs |> List.forall(fun(role,path)->pathCurrent path && List.tryHead path=root role)) &&
        (closure Set.empty [row.DescriptorBinding]=Some(facts |> Map.keys |> Set.ofSeq)) &&
        (facts.TryFind row.Record |> Option.exists(fun fact -> fact.Text=["Binding";"Parameter";"Hypothesis"])) &&
        (hypothesis |> Option.bind facts.TryFind |> Option.exists(fun fact->fact.Text=["Identity";"Version";"Source"])) &&
        ([row.Contract.Hypothesis.Identity;row.Contract.Hypothesis.Version;row.Contract.Hypothesis.Source] |> List.forall(System.String.IsNullOrWhiteSpace >> not)) &&
        literal CallbackAbsenceInputRole.Binding "string" [row.Contract.Binding] [] &&
        (inputs.TryFind CallbackAbsenceInputRole.Parameter |> Option.bind List.tryLast |> Option.bind facts.TryFind |> Option.exists(fun fact -> (fact.Form="integer" || fact.Form="unsigned-integer") && fact.Numbers=[bigint row.Parameter] && fact.References.IsEmpty && fact.Children.IsEmpty)) &&
        literal CallbackAbsenceInputRole.HypothesisIdentity "string" [row.Contract.Hypothesis.Identity] [] &&
        literal CallbackAbsenceInputRole.HypothesisVersion "string" [row.Contract.Hypothesis.Version] [] &&
        literal CallbackAbsenceInputRole.HypothesisSource "string" [row.Contract.Hypothesis.Source] []

    let private bufferAbsenceAccountCurrent (boundary: BoundaryEmissionProjection) (row: BoundaryBufferAbsence) =
        let facts = row.DeclarationFacts
        let field record name =
            facts.TryFind record |> Option.bind (fun fact ->
                if fact.Form = "record" && fact.Text.Length = fact.References.Length && fact.Children = fact.References && fact.Numbers.IsEmpty then
                    List.zip fact.Text fact.References |> List.filter (fst >> (=) name) |> function [_, id] -> Some id | _ -> None
                else None)
        let pathCurrent (path: NodeId list) =
            not path.IsEmpty && (path |> List.forall facts.ContainsKey) &&
            (path |> List.pairwise |> List.forall (fun (before, after) ->
                match facts.TryFind before with
                | Some fact when fact.Form = "quotation" || fact.Form = "annotation" || fact.Form = "reference" || fact.Form = "binding" ->
                    fact.References = [after] && (fact.Form <> "binding" || fact.Numbers = [0I; 0I])
                | _ -> false))
        let roles =
            [ BufferAbsenceInputRole.Binding; BufferAbsenceInputRole.Parameter; BufferAbsenceInputRole.Hypothesis
              BufferAbsenceInputRole.HypothesisIdentity; BufferAbsenceInputRole.HypothesisVersion; BufferAbsenceInputRole.HypothesisSource ]
        let inputs = Map.ofList row.Inputs
        let hypothesis = field row.Record "Hypothesis"
        let root = function
            | BufferAbsenceInputRole.Binding -> field row.Record "Binding"
            | BufferAbsenceInputRole.Parameter -> field row.Record "Parameter"
            | BufferAbsenceInputRole.Hypothesis -> hypothesis
            | BufferAbsenceInputRole.HypothesisIdentity -> hypothesis |> Option.bind (fun id -> field id "Identity")
            | BufferAbsenceInputRole.HypothesisVersion -> hypothesis |> Option.bind (fun id -> field id "Version")
            | BufferAbsenceInputRole.HypothesisSource -> hypothesis |> Option.bind (fun id -> field id "Source")
        let literal role form texts numbers =
            inputs.TryFind role |> Option.bind List.tryLast |> Option.bind facts.TryFind
            |> Option.exists (fun fact -> fact.Form = form && fact.Text = texts && fact.Numbers = numbers && fact.References.IsEmpty && fact.Children.IsEmpty)
        let nominal = facts.TryFind row.Record |> Option.exists (fun fact ->
            match fact.SourceType with
            | TypeIdentity.Application(constructor, []) ->
                constructor.Declaration.Module = ["BAREWire"; "Descriptors"] &&
                (constructor.Declaration.Name = "BufferAbsenceContract" || constructor.Declaration.Name = "Descriptors.BufferAbsenceContract") &&
                constructor.Parameters = [] && constructor.NativeKind = None
            | _ -> false)
        let immutable = facts.TryFind row.DescriptorBinding |> Option.exists (fun fact ->
            fact.Form = "binding" && fact.Numbers = [0I; 0I] && fact.Children = (row.SourcePath |> List.tryHead |> Option.toList))
        let quote = facts.TryFind row.Quote |> Option.exists (fun fact -> fact.Form = "quotation")
        let receiver =
            match boundary.Imports.TryFind row.Import with
            | Some imported ->
                match nonFixedFormalIndex imported.DeclarationFacts imported.Identity row.Parameter
                      |> Option.bind (fun fi -> List.tryItem fi imported.Parameters) with
                | Some(formal, BoundaryScalar.ReadOnlyBytes declId) when formal = row.Formal && declId = row.BufferDeclaration ->
                    boundary.ReadOnlyBufferDeclarations.TryFind declId |> Option.exists (fun decl ->
                        decl.Parameter = row.Parameter &&
                        decl.Contract.Binding = row.Contract.Binding &&
                        row.Contract.Parameter = row.Parameter &&
                        decl.Contract.Hypothesis.Identity <> row.Contract.Hypothesis.Identity)
                | Some(formal, BoundaryScalar.WritableBytes declId) when formal = row.Formal && declId = row.BufferDeclaration ->
                    boundary.WritableBufferDeclarations.TryFind declId |> Option.exists (fun decl ->
                        decl.Parameter = row.Parameter &&
                        decl.Contract.Binding = row.Contract.Binding &&
                        row.Contract.Parameter = row.Parameter &&
                        decl.Contract.Hypothesis.Identity <> row.Contract.Hypothesis.Identity)
                | _ -> false
            | None -> false
        let rec closure seen pending =
            match pending with
            | [] -> Some seen
            | id :: rest when Set.contains id seen -> closure seen rest
            | id :: rest -> facts.TryFind id |> Option.bind (fun fact -> closure (Set.add id seen) (fact.References @ fact.Children @ rest))
        nominal && immutable && quote && receiver && pathCurrent row.SourcePath && List.tryLast row.SourcePath = Some row.Record && List.contains row.Quote row.SourcePath &&
        List.map fst row.Inputs = roles &&
        (row.Inputs |> List.forall (fun (role, path) -> pathCurrent path && List.tryHead path = root role)) &&
        (closure Set.empty [row.DescriptorBinding] = Some(facts |> Map.keys |> Set.ofSeq)) &&
        (facts.TryFind row.Record |> Option.exists (fun fact -> fact.Text = ["Binding"; "Parameter"; "Hypothesis"])) &&
        (hypothesis |> Option.bind facts.TryFind |> Option.exists (fun fact -> fact.Text = ["Identity"; "Version"; "Source"])) &&
        ([row.Contract.Hypothesis.Identity; row.Contract.Hypothesis.Version; row.Contract.Hypothesis.Source] |> List.forall (System.String.IsNullOrWhiteSpace >> not)) &&
        literal BufferAbsenceInputRole.Binding "string" [row.Contract.Binding] [] &&
        (inputs.TryFind BufferAbsenceInputRole.Parameter |> Option.bind List.tryLast |> Option.bind facts.TryFind |> Option.exists (fun fact ->
            (fact.Form = "integer" || fact.Form = "unsigned-integer") && fact.Numbers = [bigint row.Parameter] && fact.References.IsEmpty && fact.Children.IsEmpty)) &&
        literal BufferAbsenceInputRole.HypothesisIdentity "string" [row.Contract.Hypothesis.Identity] [] &&
        literal BufferAbsenceInputRole.HypothesisVersion "string" [row.Contract.Hypothesis.Version] [] &&
        literal BufferAbsenceInputRole.HypothesisSource "string" [row.Contract.Hypothesis.Source] []

    /// The stored entry selects a code ABI witness, never another optional
    /// operand's activation. Sharing is restricted to the complete optional
    /// during-call use inventory; ordinary and process-exit uses stay exact.
    let private optionalCodeWitness (revision:Revision) (entry:BoundaryClosedEntry) (receiving:BoundaryCallbackInvocation) =
        let boundary=revision.Emission.Boundary
        let optionalOnly =
            boundary.Calls.Values |> Seq.forall(fun call -> call.Arguments |> List.indexed |> List.forall(fun(ordinal,operand) ->
                let uses=entry.Transport.Contains operand.Actual || (operand.OptionalEntry |> Option.toList |> List.collect BoundaryOptionalEntryChoice.leaves |> List.exists(fun selected->selected.Formation=Some entry.Formation))
                not uses ||
                match operand.OptionalEntry,operand.Abi with
                | Some choice,BoundaryScalar.Entry identity ->
                    match choice |> BoundaryOptionalEntryChoice.leaves |> List.filter(fun selected -> selected.CaseOrdinal=1 && selected.Payload.IsSome && selected.Formation=Some entry.Formation) with
                    | [selected] ->
                        match boundary.CallbackInvocations.TryFind identity,revision.CurrentClaims.TryFind selected.Obligation with
                        | Some invocation,Some {Body=ObligationBody.OptionalEntryArgumentConversion model} ->
                            (match invocation.Extent with BoundaryCallbackExtent.DuringCall | BoundaryCallbackExtent.Retained _ -> true | BoundaryCallbackExtent.ProcessExit _ -> false) &&
                            invocation.Import=call.Import &&
                            (boundary.Imports.TryFind call.Import |> Option.bind (fun imp -> nonFixedFormalIndex imp.DeclarationFacts imp.Identity invocation.Parameter) = Some ordinal) &&
                            model.Call=call.Site && model.Parameter=ordinal && model.Actual=operand.Actual &&
                            model.Formation=entry.Formation && model.Invocation=identity
                        | _ -> false
                    | _ -> false
                | _ -> false))
        match boundary.CallbackInvocations.TryFind entry.Invocation with
        | Some witness ->
            entry.Registrations.IsEmpty &&
            (match receiving.Extent with BoundaryCallbackExtent.DuringCall | BoundaryCallbackExtent.Retained _ -> true | BoundaryCallbackExtent.ProcessExit _ -> false) &&
            witness.Extent = receiving.Extent &&
            receiving.Signature=witness.Signature && witness.Signature.CallingConvention="CDecl" &&
            (entry.Invocation=receiving.Identity || optionalOnly)
        | _ -> false

    /// The literals the storage, view and sentinel proofs of string literals name:
    /// the sources of every current claim with one of those bodies. Claim facts
    /// have no executable SemanticNode body in a live publication.
    let private literalsWithProofs (revision: Revision) : NodeId list =
        revision.CurrentClaims
        |> Map.toList
        |> List.filter (fun (_, info) ->
            match info.Body with
            | ObligationBody.StorageReservation _
            | ObligationBody.ViewContainment _
            | ObligationBody.MaterializedNulSentinel _
            | ObligationBody.OmittedNulSentinel -> true
            | _ -> false)
        |> List.collect (fun (id, _) -> revision.ObligationSources.TryFind id |> Option.toList |> List.concat |> List.concat)

    /// Every part of a revision that names nodes, with the identities it names. The
    /// list is generated from the contract types (tools/GenerateIntegrity.fsx) and
    /// holds every position of a revision where an identity is stored.
    let named (revision: Revision) : (string * NodeId list) list =
        IntegrityNamed.named revision

    /// Every reference from one part of a revision to the rows of a table: the part
    /// that refers, the identities it names, the table referred to and the rows that
    /// table holds. The compiler service builds each table below for the identities
    /// named, so a published revision satisfies every one of them.
    let related (revision: Revision) : (string * NodeId list * string * Set<NodeId>) list =
        let held = revision.Nodes |> Map.toList
        let spatial = revision.Emission.Spatial
        let hardwareDeclarations =
            held |> List.choose (fun (id, node) ->
                match node.Kind with SemanticKind.Binding(_, _, _, Some DeclRoot.HardwareModule) -> Some id | _ -> None)
        let kernelDeclarations =
            held |> List.choose (fun (id, node) ->
                match node.Kind with SemanticKind.Binding(_, _, _, Some DeclRoot.KernelModule) -> Some id | _ -> None)
        let hardwareSites = spatial.Hardware |> Map.filter (fun id row -> row.Site = id) |> rows
        let kernelSites = spatial.Kernels |> Map.filter (fun id row -> row.Site = id) |> rows
        let specializedDeclaration id (node: SemanticNode) =
            match node.Kind with
            | SemanticKind.Binding(_, _, _, Some DeclRoot.HardwareModule) -> hardwareSites.Contains id
            | SemanticKind.Binding(_, _, _, Some DeclRoot.KernelModule) -> kernelSites.Contains id
            | _ -> false
        let values = held |> List.filter (fun (id, node) -> not (specializedDeclaration id node))
        let every = values |> List.map fst
        let reachable = values |> List.filter (fun (_, node) -> node.IsReachable) |> List.map fst
        let callable = revision.Emission.Callable
        let branchCalls =
            held |> List.choose (fun (id, node) ->
                match node.Kind with SemanticKind.Application _ when node.IsReachable -> Some id | _ -> None)
            |> Set.ofList
        let storage = revision.Emission.Storage
        let numeric = revision.Emission.Numeric
        let memory = revision.Emission.Memory
        let thunks =
            storage.Lazies |> Map.toList |> List.map (fun (_, contract) -> contract.Layout.Thunk) |> Set.ofList
        let lazyDeclarations =
            callable.Declarations
            |> Map.toList
            |> List.filter (fun (_, declaration) -> declaration.Context = LambdaContext.LazyThunk)
            |> List.map (fun (_, declaration) -> declaration.Implementation)
        [ // Ordinary value readings exclude only exact specialized declaration
          // shells. Their matching spatial plan remains mandatory and is
          // validated independently; it grants no operand or signature facts.
          "Nodes", every, "Emission.Callable.ValueShapes", rows callable.ValueShapes
          "Nodes", every, "Emission.Callable.AliasTargets", rows callable.AliasTargets
          "Nodes", every, "Emission.Callable.Supports", rows callable.Supports
          // A row for every reachable node.
          "Nodes (reachable)", reachable, "Emission.Numeric.SourceTypes", rows numeric.SourceTypes
          "Nodes (reachable)", reachable, "Emission.Numeric.OccurrenceRepresentations", rows numeric.OccurrenceRepresentations
          "Nodes (HardwareModule declaration)", hardwareDeclarations, "Emission.Spatial.Hardware (matching Site)", hardwareSites
          "Nodes (KernelModule declaration)", kernelDeclarations, "Emission.Spatial.Kernels (matching Site)", kernelSites
          // A row for every site a projection declares as required.
          "Emission.Numeric.Required", Set.toList numeric.Required,
            "Emission.Numeric.Values or Emission.Numeric.Unresolved", Set.union (rows numeric.Values) (rows numeric.Unresolved)
          "Emission.Numeric.OperationRequired", Set.toList numeric.OperationRequired,
            "Emission.Numeric.Operations", rows numeric.Operations
          "Emission.Numeric.ResultSites", Set.toList numeric.ResultSites,
            "Emission.Numeric.Values", rows numeric.Values
          "Emission.Memory.Required", Set.toList memory.Required,
            "Emission.Memory.Operations or Emission.Memory.Unresolved", Set.union (rows memory.Operations) (rows memory.Unresolved)
          "Emission.Spatial.Required", Set.toList spatial.Required,
            "Emission.Spatial.Hardware or Emission.Spatial.Kernels", Set.union (rows spatial.Hardware) (rows spatial.Kernels)
          "Emission.Callable.Branches.CarrierUses", Set.toList callable.Branches.CarrierUses,
            "Emission.Callable.Carriers", rows callable.Carriers
          "Emission.Callable.Branches.FlowUses", Set.toList callable.Branches.FlowUses,
            "Emission.Callable.Flows", rows callable.Flows
          "Emission.Callable.Branches.CallUses", Set.toList callable.Branches.CallUses,
            "Nodes (reachable Application)", branchCalls
          // A shared nonempty inventory covers all current carrier/flow rows.
          "Emission.Callable.Carriers (branch authority)",
            (if callable.Branches.Observations.IsEmpty then [] else Set.toList (rows callable.Carriers)),
            "Emission.Callable.Branches.CarrierUses", callable.Branches.CarrierUses
          "Emission.Callable.Flows (branch authority)",
            (if callable.Branches.Observations.IsEmpty then [] else Set.toList (rows callable.Flows)),
            "Emission.Callable.Branches.FlowUses", callable.Branches.FlowUses
          "Nodes (reachable Application, branch authority)",
            (if callable.Branches.Observations.IsEmpty then [] else Set.toList branchCalls),
            "Emission.Callable.Branches.CallUses", callable.Branches.CallUses
          // CallUses refers to source applications, including un-emitted ones.
          // It must not be checked against the narrower emitted Calls table.
          // The lazy tables refer to one another.
          "Emission.Callable.Declarations (LazyThunk)", lazyDeclarations,
            "Emission.Storage.Lazies (Layout.Thunk)", thunks
          "Emission.Storage.LazyOccurrences (values)", storage.LazyOccurrences |> Map.toList |> List.map snd,
            "Emission.Storage.Lazies", rows storage.Lazies
          "Emission.Storage.LazyValues", Set.toList storage.LazyValues,
            "Emission.Storage.LazyOccurrences", rows storage.LazyOccurrences
          "Emission.Storage.DefinitionOnlyThunks", Set.toList storage.DefinitionOnlyThunks,
            "Emission.Storage.Lazies (Layout.Thunk)", thunks
          // Every literal that has proofs has its storage row.
          "ObligationSources (literal proofs)", literalsWithProofs revision, "LiteralStorage", rows revision.LiteralStorage ]

    let private disagreeing (left: Map<NodeId, 'row>) (right: Map<NodeId, 'row>) : NodeId list =
        Set.union (rows left) (rows right)
        |> Set.toList
        |> List.filter (fun key -> left.TryFind key <> right.TryFind key)

    let private differingMembers left right =
        Set.union (Set.difference left right) (Set.difference right left) |> Set.toList

    /// The tables that hold one fact in two places, with the identities whose rows
    /// differ. The callable emission tables and shared authority copy codata unchanged.
    let agreeing (revision: Revision) : (string * string * NodeId list) list =
        let codata = revision.Codata
        let callable = revision.Emission.Callable
        [ "Emission.Callable.Carriers", "Codata.CallableCarriers", disagreeing callable.Carriers codata.CallableCarriers
          "Emission.Callable.Contracts", "Codata.CallableContracts", disagreeing callable.Contracts codata.CallableContracts
          "Emission.Callable.AggregateSlots", "Codata.CallableAggregateSlots", disagreeing callable.AggregateSlots codata.CallableAggregateSlots
          "Emission.Callable.AggregateValues", "Codata.CallableAggregateValues", disagreeing callable.AggregateValues codata.CallableAggregateValues
          "Emission.Callable.AggregateDependencies", "Codata.CallableAggregateDependencies", disagreeing callable.AggregateDependencies codata.CallableAggregateDependencies
          "Emission.Callable.Joins", "Codata.CallableJoins", disagreeing callable.Joins codata.CallableJoins
          "Emission.Callable.Flows", "Codata.CallableFlows", disagreeing callable.Flows codata.CallableFlows
          "Emission.Callable.MutableStorage", "Codata.MutableCallableStorage",
            disagreeing callable.MutableStorage codata.MutableCallableStorage
          "Emission.Callable.Branches.Observations", "Codata.CallableBranches.Observations",
            disagreeing callable.Branches.Observations codata.CallableBranches.Observations
          "Emission.Callable.Branches.CarrierUses", "Codata.CallableBranches.CarrierUses",
            differingMembers callable.Branches.CarrierUses codata.CallableBranches.CarrierUses
          "Emission.Callable.Branches.FlowUses", "Codata.CallableBranches.FlowUses",
            differingMembers callable.Branches.FlowUses codata.CallableBranches.FlowUses
          "Emission.Callable.Branches.CallUses", "Codata.CallableBranches.CallUses",
            differingMembers callable.Branches.CallUses codata.CallableBranches.CallUses ]

    /// Cross-table authority and scope consistency only. This validates stored
    /// data, never the source truth of a guard or a constructor alternative.
    let private branchScopes (revision: Revision) : IntegrityViolation list =
        let authority = revision.Emission.Callable.Branches
        let failure part reason = { Part = part; Node = None; Reason = reason }
        let scope =
            if authority.Scope = revision.Codata.CallableBranches.Scope then []
            else [failure "Emission.Callable.Branches.Scope" "The branch authority scope differs from Codata.CallableBranches.Scope."]
        let empty =
            if not authority.Observations.IsEmpty ||
               (authority.CarrierUses.IsEmpty && authority.FlowUses.IsEmpty && authority.CallUses.IsEmpty) then []
            else [failure "Emission.Callable.Branches" "An empty observation inventory has nonempty authority-use sets."]
        let partition =
            if authority.Observations.IsEmpty then [] else
            match authority.Scope, revision.Codata.WitnessSegmentation with
            | CallableBranchScope.WholeRevision, Some segmentation
                when segmentation.Regions |> List.exists (fun region -> region.Flavor = WitnessRegionKind.ScalarCallable) ->
                [failure "Codata.WitnessSegmentation" "Whole-revision callable branch authority cannot coexist with a scalar callable region."]
            | _ -> []
        scope @ empty @ partition

    /// The storage rows against the static string pool. A row that states
    /// materialization names an entry the pool has, and that entry lists the row's
    /// literal. A row that states no materialization states an established premise
    /// with its omissions. Every literal an entry lists has a row that names the entry.
    let stored (revision: Revision) : IntegrityViolation list =
        let entries = revision.StaticStringPool |> Option.map _.Entries |> Option.defaultValue []
        let violation part literal reason = { Part = part; Node = Some literal; Reason = reason }
        let named =
            revision.LiteralStorage
            |> Map.toList
            |> List.choose (fun (literal, row) ->
                match row with
                | LiteralStorage.Materialized entry when entry < 0 || entry >= entries.Length ->
                    Some (violation "LiteralStorage" literal
                            (sprintf "The storage row of node %d names pool entry %d. The pool has %d entries." (NodeId.value literal) entry entries.Length))
                | LiteralStorage.Materialized entry when not (List.contains literal entries[entry].NodeIds) ->
                    Some (violation "LiteralStorage" literal
                            (sprintf "The storage row of node %d names pool entry %d, which does not list the node." (NodeId.value literal) entry))
                | LiteralStorage.NotMaterialized (StoragePremise.Established []) ->
                    Some (violation "LiteralStorage" literal
                            (sprintf "The storage row of node %d states neither a pool entry nor an omission." (NodeId.value literal)))
                | LiteralStorage.NotMaterialized (StoragePremise.Pending _) ->
                    Some (violation "LiteralStorage" literal
                            (sprintf "The storage row of node %d states its omission premise as pending." (NodeId.value literal)))
                | _ -> None)
        let listed =
            entries
            |> List.indexed
            |> List.collect (fun (ordinal, entry) ->
                entry.NodeIds |> List.distinct |> List.choose (fun literal ->
                    match revision.LiteralStorage.TryFind literal with
                    | Some (LiteralStorage.Materialized entry) when entry = ordinal -> None
                    | _ ->
                        Some (violation "StaticStringPool.Entries" literal
                                (sprintf "Pool entry %d lists node %d, whose storage row does not name the entry." ordinal (NodeId.value literal)))))
        let legacySentinels =
            revision.CurrentClaims |> Map.toList |> List.choose (fun (claim, info) ->
                match info.Body with
                | ObligationBody.NulSentinel _ ->
                    Some (violation "CurrentClaims.LiteralSentinel" claim "Legacy NulSentinel claim lacks checked storage entry, offset, and observed byte.")
                | _ -> None)
        let sentinelClaims =
            revision.CurrentClaims |> Map.toList |> List.choose (fun (claim, info) ->
                match info.Body with
                | ObligationBody.MaterializedNulSentinel (entry, offset, observedEntry, observedOffset, observedByte) ->
                    Some (claim, Some (entry, offset, observedEntry, observedOffset, observedByte))
                | ObligationBody.OmittedNulSentinel -> Some (claim, None)
                | _ -> None)
        let sentinels =
            if sentinelClaims.IsEmpty then [] else
            let poolBytes = revision.StaticStringPool |> Option.map (fun pool -> Array.ofList pool.Bytes) |> Option.defaultValue [||]
            let poolEntries = Array.ofList entries
            let storedTexts = entries |> List.map _.Content |> Set.ofList
            let entryFile =
                match revision.DeclarationRoots with
                | (entryId, _) :: _ -> revision.Nodes.TryFind entryId |> Option.map (fun n -> n.Range.File) |> Option.defaultValue ""
                | [] -> ""
            let sourceKey id =
                let n = revision.Nodes[id]
                (if n.Range.File = entryFile then 0 else 1), n.Range.File, n.Range.Start.Line, n.Range.Start.Column, id
            let layoutKey id =
                let n = revision.Nodes[id]
                n.Range.File, n.Range.Start.Line, n.Range.Start.Column, id
            let literalText occurrence =
                match revision.Nodes.TryFind occurrence with
                | Some { IsReachable = true; Kind = SemanticKind.Literal (NativeLiteral.String text) } -> Some text
                | _ -> None
            sentinelClaims |> List.choose (fun (claim, observation) ->
                let reject reason = Some (violation "CurrentClaims.LiteralSentinel" claim reason)
                match revision.ObligationSources.TryFind claim with
                | Some [head :: _ as sources] when (Set.ofList sources).Count = sources.Length ->
                    match literalText head with
                    | Some text when sources |> List.forall (fun occurrence -> literalText occurrence = Some text) ->
                        if sources <> (sources |> List.sortBy sourceKey) then
                            reject "The claim has no exact ordered literal source group."
                        else
                        let rows = sources |> List.map (fun occurrence -> occurrence, revision.LiteralStorage.TryFind occurrence)
                        let available (_, row) =
                            match row with
                            | Some (LiteralStorage.Materialized _)
                            | Some (LiteralStorage.NotMaterialized (StoragePremise.Established (_ :: _))) -> true
                            | _ -> false
                        let materialized =
                            rows |> List.choose (fun (occurrence, row) ->
                                match row with
                                | Some (LiteralStorage.Materialized entry) -> Some (occurrence, entry)
                                | _ -> None)
                        if not (List.forall available rows) then
                            reject "The claim names a literal without materialized storage or an established omission."
                        else
                            match observation, materialized, revision.StaticStringPool with
                            | None, [], _ when not (storedTexts.Contains text) -> None
                            | None, _, _ -> reject "An omitted sentinel names text with materialized storage."
                            | Some (ordinal, relative, observedEntry, observedOffset, observedByte), _ :: _, Some _
                                when ordinal >= 0 && ordinal < poolEntries.Length ->
                                let entry = poolEntries[ordinal]
                                let expectedEntryIds = materialized |> List.map fst |> List.sortBy layoutKey
                                if entry.Content <> text || entry.NodeIds <> expectedEntryIds ||
                                   (materialized |> List.exists (snd >> (<>) ordinal)) then
                                    reject "The named pool entry differs from the materialized literal occurrences."
                                elif relative <> entry.Length || relative < 0 || relative >= entry.StorageLength ||
                                     entry.Offset < 0 || entry.Offset > poolBytes.Length || relative >= poolBytes.Length - entry.Offset then
                                    reject "The claimed offset does not name the terminator of the checked pool entry."
                                elif observedEntry <> ordinal then
                                    reject "The observed pool entry differs from the materialized literal entry."
                                elif observedOffset <> relative then
                                    reject "The observed pool offset differs from the claimed terminator offset."
                                elif poolBytes[poolEntries[observedEntry].Offset + observedOffset] <> observedByte then
                                    reject "The claimed byte differs from the byte at the checked terminator offset."
                                else None
                            | _ -> reject "The claim has no matching materialized storage in its named pool."
                    | _ -> reject "The claim's sources do not name one reachable literal text."
                | _ -> reject "The claim has no exact ordered literal source group.")
        let poolCoverage =
            match revision.StaticStringPool with
            | None -> []
            | Some pool ->
                let coveredEntries =
                    sentinelClaims
                    |> List.choose (fun (claim, observation) ->
                        match observation with
                        | Some (ordinal, _, _, _, _) -> Some (ordinal, claim)
                        | None -> None)
                    |> List.groupBy fst
                    |> Map.ofList
                entries
                |> List.indexed
                |> List.collect (fun (ordinal, entry) ->
                    match entry.NodeIds, coveredEntries.TryFind ordinal with
                    | [], _ ->
                        [ violation "CurrentClaims.LiteralSentinel" pool.DeclarationNode
                            (sprintf "Pool entry %d lists no materialized literal occurrences." ordinal) ]
                    | head :: _, None ->
                        [ violation "CurrentClaims.LiteralSentinel" head
                            (sprintf "Pool entry %d has no materialized terminator sentinel claim." ordinal) ]
                    | _ :: _, Some [ _ ] -> []
                    | _ :: _, Some duplicates ->
                        duplicates |> List.map (fun (_, claim) ->
                            violation "CurrentClaims.LiteralSentinel" claim
                                (sprintf "Pool entry %d has duplicate materialized terminator sentinel claims." ordinal)))
        named @ listed @ legacySentinels @ sentinels @ poolCoverage

    /// The string byte view and string extent rows against their participants. A row
    /// states established participants, one of which names the row's site in the role
    /// Site, and the sources of its edge are the nodes of its participants in order. An
    /// omitted actual is in the group of an omission site with the same ordinal, and an
    /// omission site with one ordinal has exactly one omitted actual. A callee's body is in
    /// the group of a callee; a callee's arguments and parameters are in the group of a call
    /// in whose group a callee occurs, with exactly one argument and exactly one parameter at
    /// each of its ordinals.
    let incidence (revision: Revision) : IntegrityViolation list =
        let violation part site reason = { Part = part; Node = Some site; Reason = reason }
        let pairedRoles siteRole actualRole part site (participants: Participant list) =
            let sites =
                participants
                |> List.filter (fun participant -> participant.Role = siteRole)
                |> List.map (fun participant -> participant.Node, participant.Ordinal)
                |> List.distinct
            let actuals = participants |> List.filter (fun participant -> participant.Role = actualRole)
            let unplaced =
                actuals
                |> List.filter (fun actual -> not (List.contains (actual.Group, actual.Ordinal) sites))
                |> List.map (fun actual ->
                    violation part site
                        (sprintf "The omitted actual %d of the string borrow row of node %d is not in the group of an omission site at ordinal %d."
                            (NodeId.value actual.Node) (NodeId.value site) actual.Ordinal))
            let counted =
                sites
                |> List.map (fun (omission, ordinal) ->
                    omission, ordinal, actuals |> List.filter (fun actual -> actual.Group = omission && actual.Ordinal = ordinal) |> List.length)
                |> List.filter (fun (_, _, count) -> count <> 1)
                |> List.map (fun (omission, ordinal, count) ->
                    violation part site
                        (sprintf "The omission site %d at ordinal %d of the string borrow row of node %d has %d omitted actuals, not one."
                            (NodeId.value omission) ordinal (NodeId.value site) count))
            unplaced @ counted
        let paired part site (participants: Participant list) =
            let initializerPositions = participants |> List.choose (fun participant ->
                match participant.Role with
                | ParticipantRole.OmissionBinding | ParticipantRole.OmittedInitializer when participant.Ordinal <> 0 ->
                    Some (violation part site "An initializer omission participant has a position although its role is non-positional.")
                | _ -> None)
            pairedRoles ParticipantRole.OmissionSite ParticipantRole.OmittedActual part site participants
            @ pairedRoles ParticipantRole.OmissionBinding ParticipantRole.OmittedInitializer part site participants
            @ initializerPositions
        let owned part site (participants: Participant list) =
            let callees = participants |> List.filter (fun participant -> participant.Role = ParticipantRole.Callee)
            let lambdas = callees |> List.map _.Node |> Set.ofList
            let calls = callees |> List.map _.Group |> Set.ofList
            let placed =
                participants
                |> List.choose (fun participant ->
                    match participant.Role with
                    | ParticipantRole.CalleeBody when not (lambdas.Contains participant.Group) ->
                        Some (violation part site
                                (sprintf "The callee body %d of the string borrow row of node %d is not in the group of a callee."
                                    (NodeId.value participant.Node) (NodeId.value site)))
                    | ParticipantRole.CalleeArgument | ParticipantRole.CalleeParameter when not (calls.Contains participant.Group) ->
                        Some (violation part site
                                (sprintf "The callee argument or parameter %d of the string borrow row of node %d is not in the group of a call in whose group a callee occurs."
                                    (NodeId.value participant.Node) (NodeId.value site)))
                    | _ -> None)
            // The number of occurrences of a role at each ordinal in the group of a call.
            let counts role call =
                participants |> List.filter (fun participant -> participant.Role = role && participant.Group = call) |> List.countBy _.Ordinal |> Map.ofList
            let unmatched =
                calls
                |> Set.toList
                |> List.collect (fun call ->
                    let arguments, parameters = counts ParticipantRole.CalleeArgument call, counts ParticipantRole.CalleeParameter call
                    Set.union (arguments |> Map.keys |> Set.ofSeq) (parameters |> Map.keys |> Set.ofSeq)
                    |> Set.toList
                    |> List.choose (fun ordinal ->
                        match arguments.TryFind ordinal |> Option.defaultValue 0, parameters.TryFind ordinal |> Option.defaultValue 0 with
                        | 1, 1 -> None
                        | argumentCount, parameterCount ->
                            Some (violation part site
                                    (sprintf "The group of call %d of the string borrow row of node %d has %d callee arguments and %d callee parameters at ordinal %d, not one of each."
                                        (NodeId.value call) (NodeId.value site) argumentCount parameterCount ordinal))))
            placed @ unmatched
        let stated part site evidence =
            match evidence with
            | ParticipantEvidence.Pending _ ->
                [ violation part site (sprintf "The string borrow row of node %d states its participants as pending." (NodeId.value site)) ]
            | ParticipantEvidence.Established participants
                when not (participants |> List.exists (fun participant -> participant.Role = ParticipantRole.Site && participant.Node = site)) ->
                violation part site (sprintf "The participants of the string borrow row of node %d do not name the node in the role Site." (NodeId.value site))
                :: (paired part site participants @ owned part site participants)
            | ParticipantEvidence.Established participants -> paired part site participants @ owned part site participants
        // A pending row has no participant list to compare; `stated` reports it.
        let ordered part site (sources: NodeId list) evidence =
            match evidence with
            | ParticipantEvidence.Established participants when sources <> (participants |> List.map _.Node) ->
                [ violation part site (sprintf "The sources of the string borrow edge at node %d are not the nodes of its participants in order." (NodeId.value site)) ]
            | _ -> []
        let edges =
            revision.Edges
            |> List.collect (fun edge ->
                match edge.Role with
                | EdgeRole.StringByteView view ->
                    stated "Edges (StringByteView)" view.Site view.Participants @ ordered "Edges (StringByteView)" view.Site edge.Sources view.Participants
                | EdgeRole.StringExtent extent ->
                    stated "Edges (StringExtent)" extent.Site extent.Participants @ ordered "Edges (StringExtent)" extent.Site edge.Sources extent.Participants
                | _ -> [])
        let boundary = revision.Emission.Boundary
        let views =
            boundary.ByteViews |> Map.toList |> List.collect (fun (_, view) -> stated "Emission.Boundary.ByteViews" view.Site view.Participants)
        let extents =
            boundary.StringExtents |> Map.toList |> List.collect (fun (_, extent) -> stated "Emission.Boundary.StringExtents" extent.Site extent.Participants)
        edges @ views @ extents

    let private defect part node reason = { Part = part; Node = Some node; Reason = reason }

    let private missingBody part node =
        defect part node (sprintf "Node %d is named and is not held by the revision." (NodeId.value node))

    let private missingRow part table node =
        defect part node (sprintf "Node %d is named by %s and has no row in %s." (NodeId.value node) part table)

    /// Compare the producer's stored traversal, rather than interpreting an
    /// unentered child or an ancestor handle as a request for its body.
    let private sourceReadings (revision: Revision) =
        let source = revision.SourceReadings
        let body node = revision.Nodes.ContainsKey node
        let header node = source.ContextHeaders.ContainsKey node
        let need part table node present =
            if present then [] else [missingRow part table node]
        let port parent kind = source.Ports.TryFind(parent, kind)
        let checkContext part focus (path: OccurrenceBreadcrumb list) =
            match RevisionNavigation.checkContext revision focus path with
            | Ok _ -> []
            | Error reason -> [defect part focus reason]
        [ for KeyValue(key, node) in revision.Nodes do
              if not node.IsReachable then yield defect "Nodes" key "An inactive source body is present in the live revision."
              match node.Kind with
              | SemanticKind.Obligation _ -> yield defect "Nodes" key "A claim belongs in CurrentClaims, not in an executable body row."
              | SemanticKind.TypeDef _ -> yield defect "Nodes" key "A type declaration belongs in settled declaration and layout facts, not in an executable body row."
              | _ -> ()
              match source.Children.TryFind key with
              | None -> yield missingRow "Nodes" "SourceReadings.Children" key
              | Some children ->
                  if children.Length <> node.Children.Length then
                      yield defect "SourceReadings.Children" key "The child disposition count differs from the original body child count."
                  for ordinal, child in List.indexed children do
                      let identity =
                          match child.Traversal with
                          | ChildTraversal.EnterLocal identity | ChildTraversal.EnterImported(_, _, identity)
                          | ChildTraversal.SourceOmitted(_, identity) -> identity
                      if child.Ordinal <> ordinal || (node.Children |> List.tryItem ordinal) <> Some identity then
                          yield defect "SourceReadings.Children" key "A child disposition differs from its original identity or ordinal."
                      match child.Traversal with
                      | ChildTraversal.EnterLocal identity when not (body identity) -> yield missingBody "Nodes.Children" identity
                      | ChildTraversal.EnterImported(scope, boundary, _) ->
                          if System.String.IsNullOrWhiteSpace scope.Identity || System.String.IsNullOrWhiteSpace boundary.Identity then
                              yield defect "SourceReadings.Children" key "An imported child has an empty scope or boundary identity."
                      | ChildTraversal.SourceOmitted(support, _) ->
                          match support with
                          | SupportKey.Rule identity | SupportKey.Declaration identity | SupportKey.CollectionMembership identity
                          | SupportKey.Absence identity | SupportKey.WholeOwningAnalysisRegion identity when System.String.IsNullOrWhiteSpace identity ->
                              yield defect "SourceReadings.Children" key "An omitted child has an empty source support identity."
                          | _ -> ()
                      | _ -> ()
              match source.Contexts.TryFind key with
              | Some contexts when not contexts.IsEmpty -> for path in contexts do yield! checkContext "SourceReadings.Contexts" key path
              | _ -> yield missingRow "Nodes" "SourceReadings.Contexts (nonempty occurrence account)" key
          for KeyValue(key, _) in source.Children do yield! need "SourceReadings.Children" "Nodes" key (body key)
          for KeyValue(key, paths) in source.Contexts do
              yield! need "SourceReadings.Contexts" "live body or SourceReadings.ContextHeaders" key (body key || header key)
              if header key && not (body key) then for path in paths do yield! checkContext "SourceReadings.Contexts" key path
          for KeyValue(key, context) in source.ContextHeaders do
              if key <> context.Identity then yield defect "SourceReadings.ContextHeaders.Identity" key "A context header is filed under a different identity."
              for KeyValue(kind, account) in context.Ports do
                  if port key kind <> Some account then yield defect "SourceReadings.ContextHeaders.Ports" key "A context header differs from its source port row."
          for KeyValue((parent, kind), account) in source.Ports do
              yield! need "SourceReadings.Ports" "live body or SourceReadings.ContextHeaders" parent (body parent || header parent)
              if kind = OccurrencePort.ModuleDeclaration then
                  yield! need "SourceReadings.Ports" "SourceReadings.ContextHeaders (module declaration port)" parent
                      (source.ContextHeaders.TryFind parent |> Option.exists (fun row -> row.Identity = parent && row.Ports.TryFind kind = Some account))
              if account.Extent < 0 || System.String.IsNullOrWhiteSpace account.Stamp then yield defect "SourceReadings.Ports" parent "A source port has an invalid extent or an empty stamp."
              for KeyValue(ordinal, child) in account.Positions do
                  if ordinal < 0 || ordinal >= account.Extent then yield defect "SourceReadings.Ports.Positions" parent "A sparse source port position is outside its original extent."
                  yield! need "SourceReadings.Ports.Positions" "live occurrence or SourceReadings.ContextHeaders" child (body child || header child)
          for entry in source.Entries do
              let present = match entry.Reason with SourceEntryReason.BoundaryScope -> body entry.Focus || header entry.Focus | _ -> body entry.Focus
              yield! need "SourceReadings.Entries.Focus" "the entry's live body or boundary context header" entry.Focus present
              if body entry.Focus && not (source.Contexts.TryFind entry.Focus |> Option.exists (List.contains entry.Context)) then
                  yield defect "SourceReadings.Entries.Context" entry.Focus "The entry occurrence is absent from its stored context account."
              yield! checkContext "SourceReadings.Entries.Context" entry.Focus entry.Context
          for KeyValue(site, bindingUse) in source.BindingUses do
              match revision.Nodes.TryFind site with
              | Some { Kind = SemanticKind.VarRef(_, Some binding) } when binding = bindingUse.Binding && not (System.String.IsNullOrWhiteSpace bindingUse.Name) -> ()
              | _ -> yield defect "SourceReadings.BindingUses" site "A resolved use contract differs from its live reference occurrence."
              if bindingUse.HasProgramSlotAuthority && not (revision.Emission.Storage.SlotAuthorities.Contains bindingUse.Binding) then
                  yield missingRow "SourceReadings.BindingUses.Binding" "Emission.Storage.SlotAuthorities" bindingUse.Binding ]

    /// Current claims and their grouped source account are compared as facts.
    /// Source identities in that account are proof premises, not body lookups.
    let private claims (revision: Revision) =
        let claims = rows revision.CurrentClaims
        let groups = rows revision.ObligationSources
        let missing =
            [ for id in Set.difference claims groups do
                  yield missingRow "CurrentClaims" "ObligationSources" id
              for id in Set.difference groups claims do
                  yield missingRow "ObligationSources" "CurrentClaims" id ]
        let current = revision.CurrentClaims |> Map.toList |> List.map snd
        let inventory =
            if List.sort current = List.sort revision.Obligations then []
            else [{ Part = "Obligations"; Node = None; Reason = "The discharge inventory differs from the complete current claim account." }]
        let incidence =
            revision.Edges
            |> List.filter (fun edge -> edge.Role = EdgeRole.Constrains)
            |> List.groupBy _.Target
            |> List.collect (fun (claim, edges) ->
                let sources = edges |> List.map _.Sources
                if revision.ObligationSources.TryFind claim = Some sources then []
                else [defect "Edges (Constrains)" claim "The ordered constraint sources differ from the current claim's grouped source account."])
        let optionalOwners =
            [ for KeyValue(id, claim) in revision.CurrentClaims do
                  match claim.Body with
                  | ObligationBody.OptionalEntryArgumentConversion _ | ObligationBody.OptionalEntryAbsenceArgumentConversion _ ->
                      let owners = revision.Emission.Boundary.Calls.Values |> Seq.collect (fun call ->
                          call.Arguments |> List.collect (fun operand -> operand.OptionalEntry |> Option.toList |> List.collect BoundaryOptionalEntryChoice.leaves |> List.filter (fun selected -> selected.Obligation=id))) |> Seq.length
                      if owners<>1 then yield defect "CurrentClaims.OptionalEntry" id "A finite optional-entry source plan requires one exact current per-call operand owner."
                  | _ -> () ]
        missing @ inventory @ incidence @ optionalOwners

    /// A region names selected body members separately from source-owned proof
    /// supports. The latter are covered by an explicit whole-owner policy and
    /// current source authorization; they never demand inactive body residency.
    let private regions (revision: Revision) =
        let checkDigest regionId root part digestName expectedPrefix otherPrefixes raw =
            if System.String.IsNullOrWhiteSpace raw then
                None,
                [ { Part = part; Node = root
                    Reason = sprintf "[WSEG-002] Witness region '%s' has a missing or empty %s." regionId digestName } ]
            else
                match otherPrefixes |> List.tryFind (fun (prefix, _) -> raw.StartsWith(prefix, System.StringComparison.Ordinal)) with
                | Some(_, foreignName) ->
                    None,
                    [ { Part = part; Node = root
                        Reason = sprintf "[WSEG-003] Cross-digest substitution in witness region '%s': %s carries a %s domain payload." regionId digestName foreignName } ]
                | None ->
                    if not (raw.StartsWith(expectedPrefix, System.StringComparison.Ordinal)) then
                        None,
                        [ { Part = part; Node = root
                            Reason = sprintf "[WSEG-004] Witness region '%s' %s lacks required domain prefix '%s'." regionId digestName expectedPrefix } ]
                    else
                        let payload = raw.Substring(expectedPrefix.Length)
                        if System.String.IsNullOrWhiteSpace payload then
                            None,
                            [ { Part = part; Node = root
                                Reason = sprintf "[WSEG-002] Witness region '%s' has an empty %s payload after domain prefix '%s'." regionId digestName expectedPrefix } ]
                        else Some payload, []
        let checkParticipants regionId root (participants: ProofSupportParticipant list) =
            [ if participants |> List.exists (fun p -> System.String.IsNullOrWhiteSpace p.Address || System.String.IsNullOrWhiteSpace p.Group || p.Ordinal < 0) then
                  yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = root
                          Reason = sprintf "[WSEG-006] Witness region '%s' has a proof-support participant with a blank canonical address/group or negative ordinal." regionId }
              if (List.distinct participants).Length <> participants.Length then
                  yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = root
                          Reason = sprintf "[WSEG-006] Witness region '%s' repeats an identical canonical proof-support participant row." regionId } ]
        let checkCensuses regionId root (censuses: ProofSupportCensus list) =
            [ for census in censuses do
                  if System.String.IsNullOrWhiteSpace census.Identity then
                      yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = root
                              Reason = sprintf "[WSEG-007] Witness region '%s' has a proof-support census row with a blank canonical identity." regionId }
                  if census.Entries.IsEmpty || (census.Entries |> Set.exists System.String.IsNullOrWhiteSpace) then
                      yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = root
                              Reason = sprintf "[WSEG-007] Witness region '%s' census '%s' cannot have an empty or blank canonical entry set." regionId census.Identity }
              let censusKeys = censuses |> List.map (fun census -> census.Kind, census.Identity)
              if (List.distinct censusKeys).Length <> censusKeys.Length then
                  yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = root
                          Reason = sprintf "[WSEG-007] Witness region '%s' repeats a proof-support census dependency key." regionId } ]
        revision.Codata.WitnessSegmentation
        |> Option.toList
        |> List.collect (fun segmentation ->
            let identities = segmentation.Regions |> List.map _.Identity |> Set.ofList
            let duplicateIdentities =
                segmentation.Regions
                |> List.groupBy _.Identity
                |> List.choose (fun (id, rows) -> if rows.Length > 1 && not (System.String.IsNullOrWhiteSpace id) then Some id else None)
                |> Set.ofList
            segmentation.Regions |> List.collect (fun region ->
                let regionLabel = if System.String.IsNullOrWhiteSpace region.Identity then "<blank>" else region.Identity
                let interfacePayload, interfaceDefects =
                    checkDigest
                        regionLabel region.Root
                        "Codata.WitnessSegmentation.Regions.CallableInterfaceDigest"
                        "CallableInterfaceDigest"
                        CallableInterfaceDigest.DomainPrefix
                        [ SemanticRealizationDigest.DomainPrefix, "SemanticRealizationDigest"
                          CanonicalProofSupportDigest.DomainPrefix, "CanonicalProofSupportDigest" ]
                        (CallableInterfaceDigest.value region.CallableInterfaceDigest)
                let realizationPayload, realizationDefects =
                    checkDigest
                        regionLabel region.Root
                        "Codata.WitnessSegmentation.Regions.SemanticRealizationDigest"
                        "SemanticRealizationDigest"
                        SemanticRealizationDigest.DomainPrefix
                        [ CallableInterfaceDigest.DomainPrefix, "CallableInterfaceDigest"
                          CanonicalProofSupportDigest.DomainPrefix, "CanonicalProofSupportDigest" ]
                        (SemanticRealizationDigest.value region.SemanticRealizationDigest)
                let proofPayload, proofDefects =
                    checkDigest
                        regionLabel region.Root
                        "Codata.WitnessSegmentation.Regions.CanonicalProofSupportDigest"
                        "CanonicalProofSupportDigest"
                        CanonicalProofSupportDigest.DomainPrefix
                        [ CallableInterfaceDigest.DomainPrefix, "CallableInterfaceDigest"
                          SemanticRealizationDigest.DomainPrefix, "SemanticRealizationDigest" ]
                        (CanonicalProofSupportDigest.value region.CanonicalProofSupportDigest)
                let substitutionPayloadDefects =
                    [ match realizationPayload, proofPayload with
                      | Some r, Some p when r = p ->
                          yield { Part = "Codata.WitnessSegmentation.Regions.CanonicalProofSupportDigest"; Node = region.Root
                                  Reason = sprintf "[WSEG-003] Cross-digest substitution in witness region '%s': CanonicalProofSupportDigest reuses the identical digest payload of SemanticRealizationDigest." regionLabel }
                      | _ -> ()
                      match interfacePayload, proofPayload with
                      | Some i, Some p when i = p ->
                          yield { Part = "Codata.WitnessSegmentation.Regions.CanonicalProofSupportDigest"; Node = region.Root
                                  Reason = sprintf "[WSEG-003] Cross-digest substitution in witness region '%s': CanonicalProofSupportDigest reuses the identical digest payload of CallableInterfaceDigest." regionLabel }
                      | _ -> ()
                      match interfacePayload, realizationPayload with
                      | Some i, Some r when i = r ->
                          yield { Part = "Codata.WitnessSegmentation.Regions.SemanticRealizationDigest"; Node = region.Root
                                  Reason = sprintf "[WSEG-003] Cross-digest substitution in witness region '%s': SemanticRealizationDigest reuses the identical digest payload of CallableInterfaceDigest." regionLabel }
                      | _ -> () ]
                let hasNumericMemberOp =
                    revision.Emission.Numeric.Operations.Values
                    |> Seq.exists (fun op -> region.Members.Contains op.Site)
                let ownsConstrainedClaim =
                    revision.CurrentClaims
                    |> Map.exists (fun claimNode _ ->
                        let constrained = revision.ObligationSources.TryFind claimNode |> Option.defaultValue [] |> List.concat
                        not constrained.IsEmpty && (constrained |> List.forall region.Members.Contains))
                let checkClassifiedRequirements (participants: ProofSupportParticipant list) (censuses: ProofSupportCensus list) =
                    [ if hasNumericMemberOp && not (censuses |> List.exists (fun c -> c.Kind = ProofSupportCensusKind.NumericInterface)) then
                          yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = region.Root
                                  Reason = sprintf "[WSEG-007] Witness region '%s' contains numeric operations in Emission.Numeric.Operations and lacks a NumericInterface census dependency row in ProofSupportCoverage." regionLabel }
                      if ownsConstrainedClaim && participants.IsEmpty then
                          yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = region.Root
                                  Reason = sprintf "[WSEG-006] Witness region '%s' owns constrained obligations in CurrentClaims and lacks canonical proof-support participants in ProofSupportCoverage." regionLabel } ]
                let coverageDefects =
                    match region.ProofSupportCoverage with
                    | ProofSupportCoverage.Unclassified(reason, supports) ->
                        [ if System.String.IsNullOrWhiteSpace reason then
                              yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = region.Root
                                      Reason = sprintf "[WSEG-005] Unclassified proof-support coverage in witness region '%s' requires a nonempty classification reason." regionLabel }
                          if supports.IsEmpty || (supports |> Set.exists System.String.IsNullOrWhiteSpace) then
                              yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = region.Root
                                      Reason = sprintf "[WSEG-005] Unclassified proof-support coverage in witness region '%s' cannot claim an empty or blank support set." regionLabel } ]
                    | ProofSupportCoverage.Local(participants, censuses) ->
                        checkParticipants regionLabel region.Root participants @
                        checkCensuses regionLabel region.Root censuses @
                        checkClassifiedRequirements participants censuses
                    | ProofSupportCoverage.Shared(sharedRegions, participants, censuses) ->
                        [ if sharedRegions.IsEmpty || (sharedRegions |> Set.exists System.String.IsNullOrWhiteSpace) then
                              yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = region.Root
                                      Reason = sprintf "[WSEG-008] Shared proof-support coverage in witness region '%s' requires a nonempty set of shared region identities." regionLabel }
                          elif (Set.remove region.Identity sharedRegions).IsEmpty then
                              yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = region.Root
                                      Reason = sprintf "[WSEG-008] Shared proof-support coverage in witness region '%s' must name at least one sibling region." regionLabel }
                          for sharedRegion in sharedRegions do
                              if not (System.String.IsNullOrWhiteSpace sharedRegion) && not (identities.Contains sharedRegion) then
                                  yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = region.Root
                                          Reason = sprintf "[WSEG-008] Shared proof-support coverage in witness region '%s' names unknown region '%s'." regionLabel sharedRegion } ]
                        @ checkParticipants regionLabel region.Root participants
                        @ checkCensuses regionLabel region.Root censuses
                        @ checkClassifiedRequirements participants censuses
                    | ProofSupportCoverage.Global(participants, censuses) ->
                        [ if censuses.IsEmpty then
                              yield { Part = "Codata.WitnessSegmentation.Regions.ProofSupportCoverage"; Node = region.Root
                                      Reason = sprintf "[WSEG-007] Global proof-support coverage in witness region '%s' requires at least one closed-world census dependency row." regionLabel } ]
                        @ checkParticipants regionLabel region.Root participants
                        @ checkCensuses regionLabel region.Root censuses
                        @ checkClassifiedRequirements participants censuses
                [ if System.String.IsNullOrWhiteSpace region.Identity then
                      yield { Part = "Codata.WitnessSegmentation.Regions.Identity"; Node = region.Root
                              Reason = "[WSEG-001] A witness region requires a nonempty canonical identity." }
                  elif duplicateIdentities.Contains region.Identity then
                      yield { Part = "Codata.WitnessSegmentation.Regions.Identity"; Node = region.Root
                              Reason = sprintf "[WSEG-001] Duplicate witness region identity '%s' in WitnessSegmentation." region.Identity }
                  yield! interfaceDefects
                  yield! realizationDefects
                  yield! proofDefects
                  yield! substitutionPayloadDefects
                  yield! coverageDefects
                  for memberId in region.Members do
                      if not (revision.Nodes.ContainsKey memberId) then yield missingBody "Codata.WitnessSegmentation.Regions.Members" memberId
                  match region.OwnerSupport with
                  | SupportKey.WholeOwningAnalysisRegion identity when not (System.String.IsNullOrWhiteSpace identity) -> ()
                  | _ -> yield { Part = "Codata.WitnessSegmentation.Regions.OwnerSupport"; Node = region.Root
                                 Reason = "A witness region requires a nonempty whole owning analysis region support account." }
                  for dependency in region.Dependencies do
                      if not (identities.Contains dependency) then
                          yield { Part = "Codata.WitnessSegmentation.Regions.Dependencies"; Node = region.Root
                                  Reason = "A witness region names a dependency outside the stored region account." }
                  for id in region.Root |> Option.toList do
                      if not (region.Members.Contains id) then
                          yield missingRow "Codata.WitnessSegmentation.Regions.Root" "the region's Members" id
                  for id in region.Anchor |> Option.toList do
                      if not (revision.Nodes.ContainsKey id || revision.SourceReadings.ContextHeaders.ContainsKey id) then
                          yield missingRow "Codata.WitnessSegmentation.Regions.Anchor" "live body or SourceReadings.ContextHeaders" id ]))

    /// References which a passive callable reader actually dereferences. Proof
    /// Participants and Supports are intentionally not used to justify these.
    let private callableRows (revision: Revision) =
        let callable = revision.Emission.Callable
        let numeric = revision.Emission.Numeric
        let need part table node present = if present then [] else [missingRow part table node]
        let implementation part node =
            need part "Emission.Callable.Declarations" node (callable.Declarations.ContainsKey node) @
            need part "Emission.Callable.Symbols" node (callable.Symbols.ContainsKey node)
        let shape part permitted = function
            | CallableValueShape.Data node ->
                need part "SignatureData or ClosedData" node (Set.contains node permitted || callable.ClosedData.Contains node) @
                need part "Emission.Numeric.OccurrenceRepresentations" node (numeric.OccurrenceRepresentations.ContainsKey node)
            | CallableValueShape.Callable node ->
                match callable.Carriers.ContainsKey node, callable.Joins.ContainsKey node, callable.Flows.ContainsKey node with
                | true, false, false | false, true, false | false, false, true -> []
                | false, false, false -> [missingRow part "Emission.Callable.Carriers, Joins or Flows" node]
                | _ -> [defect part node "Callable component has conflicting carrier, join or flow rows."]
            | CallableValueShape.Sequence node -> need part "Emission.Storage.Sequences" node (revision.Emission.Storage.Sequences.ContainsKey node)
            | CallableValueShape.Lazy node -> need part "Emission.Storage.Lazies" node (revision.Emission.Storage.Lazies.ContainsKey node)
        [ for KeyValue(site, carrier) in callable.Carriers do
              if site <> carrier.Occurrence then yield defect "Emission.Callable.Carriers.Occurrence" site "A carrier is filed under a different occurrence."
              yield! implementation "Emission.Callable.Carriers.Implementation" carrier.Implementation
              let permitted = callable.SignatureData.TryFind site |> Option.defaultValue Set.empty
              if carrier.Parameters.Length <> carrier.ParameterShapes.Length then
                  yield defect "Emission.Callable.Carriers.ParameterShapes" site "Logical formals and parameter shapes have different lengths."
              for (_, _, formal), expected in List.zip (carrier.Parameters |> List.truncate carrier.ParameterShapes.Length) (carrier.ParameterShapes |> List.truncate carrier.Parameters.Length) do
                  yield! need "Emission.Callable.Carriers.Parameters" "Emission.Callable.ValueShapes" formal (callable.ValueShapes.TryFind formal = Some expected)
                  yield! shape "Emission.Callable.Carriers.ParameterShapes" permitted expected
              yield! need "Emission.Callable.Carriers.Result" "Emission.Callable.ValueShapes" carrier.Result (callable.ValueShapes.TryFind carrier.Result = Some carrier.ResultShape)
              yield! shape "Emission.Callable.Carriers.ResultShape" permitted carrier.ResultShape
              for omitted in carrier.OmittedParameters do
                  if not (carrier.Parameters |> List.exists (fun (_, _, formal) -> formal = omitted)) then
                      yield defect "Emission.Callable.Carriers.OmittedParameters" omitted "An omitted formal is absent from the carrier's logical parameter account."
              match callable.Declarations.TryFind carrier.Implementation with
              | Some declaration when declaration.Parameters <> carrier.Parameters || declaration.Result <> carrier.Result ->
                  yield defect "Emission.Callable.Carriers.Implementation" carrier.Implementation "The carrier signature differs from its stored declaration."
              | _ -> ()
          // The embedded row has mixed executable, signature, contract and
          // lifetime identities. Its exact canonical row owns those roles;
          // flattening them into executable references loses that distinction.
          for KeyValue(_, instance) in callable.ProgramInstances do
              let carrier = instance.Carrier
              yield! need "Emission.Callable.ProgramInstances.Carrier"
                  "Emission.Callable.Carriers with the exact callable carrier" carrier.Occurrence
                  (callable.Carriers.TryFind carrier.Occurrence = Some carrier)
              match carrier.Contract with
              | Ok identity ->
                  yield! need "Emission.Callable.ProgramInstances.Carrier.Contract"
                      "Emission.Callable.Contracts" identity (callable.Contracts.ContainsKey identity)
              | Error _ ->
                  yield defect "Emission.Callable.ProgramInstances.Carrier.Contract" carrier.Occurrence
                      "An initialized program instance has no settled receiving contract."
          for KeyValue(_, storage) in callable.MutableStorage do
              for carrier in storage.AlternativeCarriers do
                  yield! need "Emission.Callable.MutableStorage.AlternativeCarriers"
                      "Emission.Callable.Carriers with the exact callable carrier" carrier.Occurrence
                      (callable.Carriers.TryFind carrier.Occurrence = Some carrier)
                  match carrier.Contract with
                  | Ok identity ->
                      yield! need "Emission.Callable.MutableStorage.AlternativeCarriers.Contract"
                          "Emission.Callable.Contracts" identity (callable.Contracts.ContainsKey identity)
                  | Error _ ->
                      yield defect "Emission.Callable.MutableStorage.AlternativeCarriers.Contract" carrier.Occurrence
                          "A callable storage alternative has no settled receiving contract."
          for KeyValue(site, call) in callable.Calls do
              if site <> call.Site then yield defect "Emission.Callable.Calls.Site" site "A call is filed under a different site."
              yield! implementation "Emission.Callable.Calls.Implementation" call.Implementation
              for _, _, formal in call.Parameters do
                  match callable.ValueShapes.TryFind formal with
                  | Some expected -> yield! shape "Emission.Callable.Calls.Parameters" call.SignatureData expected
                  | None -> yield missingRow "Emission.Callable.Calls.Parameters" "Emission.Callable.ValueShapes" formal
              match callable.ValueShapes.TryFind call.Result with
              | Some expected -> yield! shape "Emission.Callable.Calls.Result" call.SignatureData expected
              | None -> yield missingRow "Emission.Callable.Calls.Result" "Emission.Callable.ValueShapes" call.Result
          for KeyValue(owner, contract) in revision.Emission.Storage.Lazies do
              // A lazy thunk's code identity is read through Symbols, not its body.
              yield! need "Emission.Storage.Lazies.Layout.Thunk" "Emission.Callable.Symbols" contract.Layout.Thunk (callable.Symbols.ContainsKey contract.Layout.Thunk)
              for claim in contract.Layout.Obligations do
                  yield! need "Emission.Storage.Lazies.Layout.Obligations" "CurrentClaims" claim (revision.CurrentClaims.ContainsKey claim)
              if contract.Layout.Owner <> owner then yield defect "Emission.Storage.Lazies.Layout.Owner" owner "A lazy layout is filed under a different owner." ]

    /// Duplicate carrier rows must match their current scalar account exactly.
    /// Declaration and participant identities are provenance; obligations are
    /// references to the current grouped claim account.
    let private scalarRow (revision: Revision) part expected (row: ScalarCarrier) =
        [ if row.Site <> expected then
              yield defect part expected "The embedded scalar carrier identifies a different site."
          if revision.Emission.Numeric.Values.TryFind expected <> Some row then
              yield missingRow part "Emission.Numeric.Values with the exact scalar carrier" expected
          for claim in row.Obligations do
              if not (revision.CurrentClaims.ContainsKey claim) then
                  yield missingRow part "CurrentClaims" claim ]

    let private adaptationRow part consumer operand (row: Meet) =
        [ if row.Consumer <> consumer then
              yield defect part consumer "The adaptation identifies a different consuming operation."
          if row.Operand <> operand then
              yield defect part operand "The adaptation identifies a different operand." ]

    let private numericOperationRow (revision: Revision) part (operation: NumericOperationWitness) =
        [ if not (revision.Nodes.ContainsKey operation.Site) then
              yield missingBody (part + ".Site") operation.Site
          if not (revision.Nodes.ContainsKey operation.Callee) then
              yield missingBody (part + ".Callee") operation.Callee
          for operand in operation.Operands do
              if not (revision.Nodes.ContainsKey operand.Actual) then
                  yield missingBody (part + ".Operands.Actual") operand.Actual
              for row in operand.Carrier |> Option.toList do
                  yield! scalarRow revision (part + ".Operands.Carrier") operand.Actual row
              for row in operand.Adaptation |> Option.toList do
                  yield! adaptationRow (part + ".Operands.Adaptation") operation.Site operand.Actual row
          yield! scalarRow revision (part + ".Result") operation.Site operation.Result
          for row in operation.ResultAdaptation |> Option.toList do
              yield! adaptationRow (part + ".ResultAdaptation") operation.Site operation.Site row
          for claim in operation.Obligations do
              if not (revision.CurrentClaims.ContainsKey claim) then yield missingRow (part + ".Obligations") "CurrentClaims" claim ]

    /// A numeric operation copies its ordered operands and exact scalar rows.
    /// The operand is executable; a carrier's declaration and participants are
    /// source provenance, while its obligations name current claim accounts.
    let private numericRows (revision: Revision) =
        let numeric = revision.Emission.Numeric
        [ for KeyValue(key, operation) in numeric.Operations do
              if key <> operation.Site then
                  yield defect "Emission.Numeric.Operations.Site" key "An operation is filed under a different site."
              yield! numericOperationRow revision "Emission.Numeric.Operations" operation
          for KeyValue(key, transport) in numeric.IndexTransports do
              if key <> transport.Site then
                  yield defect "Emission.Numeric.IndexTransports.Site" key "An index transport is filed under a different site."
              yield! scalarRow revision "Emission.Numeric.IndexTransports.Carrier" transport.Operand transport.Carrier ]

    /// Memory operations separate their executable operands from declaration
    /// provenance and complete source proof participants. Shared rows are exact
    /// stored copies, including the ordered requirement and snapshot accounts.
    let private memoryRows (revision: Revision) =
        let memory = revision.Emission.Memory
        let rec intrinsic seen id arguments =
            if Set.contains id seen then None else
            match revision.Nodes.TryFind id with
            | Some {Kind=SemanticKind.Intrinsic info} -> Some(info.FullName,arguments)
            | Some {Kind=SemanticKind.TypeAnnotation(inner,_)} -> intrinsic (Set.add id seen) inner arguments
            | Some {Kind=SemanticKind.Application(callee,actuals)} -> intrinsic (Set.add id seen) callee (actuals @ arguments)
            | _ -> None
        let body part id = if revision.Nodes.ContainsKey id then [] else [missingBody part id]
        let requirement part (row: RequirementWitness) =
            [ if revision.Emission.Storage.Requirements.TryFind row.Site <> Some row then
                  yield missingRow part "Emission.Storage.Requirements with the exact requirement" row.Site
              for id in [row.Site; row.Condition; row.Frontier; row.Continuation] @ Option.toList row.PatternTest do
                  yield! body (part + ".Operand") id ]
        let residence part = function
            | MemoryResidence.Stack(scope, _) -> body (part + ".Scope") scope
            | MemoryResidence.Heap(application, _) -> body (part + ".Application") application
            | MemoryResidence.ImmutableProgram _ -> []
            | MemoryResidence.Program identity ->
                if revision.Emission.Storage.ProgramStorage.Entries.ContainsKey identity then []
                else
                    let id = match identity with ProgramStorageIdentity.Allocation id | ProgramStorageIdentity.BindingSlot id -> id
                    [missingRow part "Emission.Storage.ProgramStorage.Entries" id]
        let bounds part (row: MemoryBoundsWitness) =
            [ for id in [row.Buffer; row.Index; row.Length; row.Lower; row.Upper] do yield! body (part + ".Operand") id
              yield! scalarRow revision (part + ".IndexCarrier") row.Index row.IndexCarrier
              yield! scalarRow revision (part + ".ExtentCarrier") row.Length row.ExtentCarrier
              yield! requirement (part + ".Requirement") row.Requirement ]
        let access part (row: MemoryArrayAccessWitness) =
            [ for id in [row.Site; row.Buffer; row.Index] @ Option.toList row.Value do yield! body (part + ".Operand") id
              if row.Bounds.Buffer <> row.Buffer || row.Bounds.Index <> row.Index then
                  yield defect (part + ".Bounds") row.Site "The bounds account identifies different array operands."
              yield! bounds (part + ".Bounds") row.Bounds
              for adaptation in Option.toList row.Adaptation do
                  yield! adaptationRow (part + ".Adaptation") row.Site (row.Value |> Option.defaultValue row.Site) adaptation ]
        let copyAccess part (row: MemoryArrayAccessWitness) =
            [ if memory.Operations.TryFind row.Site <> Some(MemoryWitnessOperation.ArrayAccess row) then
                  yield missingRow part "Emission.Memory.Operations with the exact array access" row.Site
              yield! access part row ]
        // This reads the producer's allocation, alias, delivery and join rows.
        // It grants no storage from an orchestration name or capacity alone.
        let asyncDelivery (allocation: MemoryArrayAllocationWitness) =
            let target id =
                let rec follows seen current =
                    if Set.contains current seen then false
                    elif current=allocation.Site then true
                    else
                        let seen=Set.add current seen
                        match revision.Nodes.TryFind current with
                        | Some {Kind=SemanticKind.Binding(_,false,_,_);Children=[value]}
                        | Some {Kind=SemanticKind.VarRef(_,Some value)}
                        | Some {Kind=SemanticKind.TypeAnnotation(value,_)} -> follows seen value
                        | Some {Kind=SemanticKind.Sequential items} when not items.IsEmpty -> follows seen (List.last items)
                        | _ -> false
                follows Set.empty id
            let orchestrations = revision.Codata.AsyncOrchestrations.Values |> Seq.filter (fun row -> row.ResultStorage=allocation.Site) |> Seq.toList
            match orchestrations with
            | [row] when row.Site=allocation.Construction.Owner && row.ResultCapacity>0 &&
                         row.ResultCapacity=row.Children.Length && row.ElementStride=allocation.ElementBytes &&
                         allocation.MinimumCount=bigint row.ResultCapacity && allocation.MaximumCount=bigint row.ResultCapacity &&
                         allocation.CountCarrier.Range=ValueRange.Bounded(bigint row.ResultCapacity,bigint row.ResultCapacity) &&
                         Set.count(Set.ofList row.Children)=row.Children.Length &&
                         row.ResultOrdering=(row.Children |> List.mapi (fun ordinal child -> ordinal,child)) &&
                         (row.Children |> List.forall revision.Codata.AsyncActivations.ContainsKey) ->
                let writes = memory.Operations.Values |> Seq.choose (function
                    | MemoryWitnessOperation.ArrayAccess write when write.Value.IsSome && target write.Buffer -> Some write
                    | _ -> None) |> Seq.toList
                let deliveries = row.ResultOrdering |> List.choose (fun (ordinal,child) ->
                    match writes |> List.filter (fun write -> write.Value=Some child) with
                    | [write] when write.Element=allocation.Element && write.Bounds.Index=write.Index && write.Bounds.Buffer=write.Buffer &&
                                   write.Bounds.IndexCarrier.Range=ValueRange.Bounded(bigint ordinal,bigint ordinal) &&
                                   write.Bounds.Requirement.Continuation=write.Site &&
                                   revision.Emission.Storage.Requirements.TryFind write.Bounds.Requirement.Site=Some write.Bounds.Requirement ->
                        Some write.Bounds.Requirement.Frontier
                    | _ -> None)
                let joins = revision.Nodes.Values |> Seq.filter (fun node ->
                    match node.Kind with
                    | SemanticKind.Sequential(stored::tail) when target stored && tail.Length=deliveries.Length+1 ->
                        match revision.Nodes.TryFind stored, revision.Nodes.TryFind(List.last tail) with
                        | Some {Kind=SemanticKind.Binding(_,false,_,_);Children=[value]}, Some {Kind=SemanticKind.VarRef(_,Some binding)} ->
                            binding=stored && target value && tail=deliveries@[List.last tail]
                        | _ -> false
                    | _ -> false) |> Seq.length
                (writes.Length=row.Children.Length && deliveries.Length=row.Children.Length && joins=1
                 && (match allocation.Residence with MemoryResidence.Stack _ -> true | _ -> false)),
                sprintf "Async storage has %d writes, %d complete deliveries and %d join blocks for %d children." writes.Length deliveries.Length joins row.Children.Length
            | _ -> false,"Async storage lacks a unique orchestration with matching owner, children, count and stride."
        let representation part site expected =
            if revision.Emission.Numeric.OccurrenceRepresentations.TryFind site = Some(Ok expected) then []
            else [missingRow part "Emission.Numeric.OccurrenceRepresentations with the exact physical carrier" site]
        let checkedResidence (construction: CheckedStringConstruction) = function
            | MemoryResidence.Stack _ -> construction.Returned.IsNone
            | MemoryResidence.Heap(application, space) ->
                construction.Returned |> Option.exists (fun row -> row.Application=application && row.Space=space)
            | _ -> false
        let storageSite = function
            | MemoryCheckedSnapshotStorage.Allocated row -> row.Site
            | MemoryCheckedSnapshotStorage.Empty row -> row.Site
        let storageCurrent construction = function
            | MemoryCheckedSnapshotStorage.Allocated row ->
                memory.Operations.TryFind row.Site=Some(MemoryWitnessOperation.ArrayAllocation row)
                && checkedResidence construction row.Residence
            | MemoryCheckedSnapshotStorage.Empty row ->
                memory.Operations.TryFind row.Site=Some(MemoryWitnessOperation.EmptySnapshot row)
                && row.Owner=construction.Owner && row.Snapshot=construction.Snapshot
                && construction.Returned.IsSome
        let capacityValues (proofs: Set<NodeId>) =
            proofs |> Set.toList |> List.choose(fun id ->
                match revision.CurrentClaims.TryFind id with
                | Some {Body=ObligationBody.CapacityFits(_,capacity)} -> Some capacity
                | _ -> None) |> List.distinct
        let emptySnapshot part (row: MemoryEmptySnapshotWitness) =
            [ for id in [row.Site;row.Snapshot;row.Owner;row.Count] do
                  yield! body (part+".Operand") id
              if revision.Emission.Numeric.SourceTypes.TryFind row.Site<>Some row.SourceType then
                  yield defect part row.Site "The empty snapshot lost its exact current producer type."
              match memory.ArrayCopies.TryFind row.Snapshot,
                    revision.Emission.Numeric.Values.TryFind row.Count with
              | Some copy,Some count when copy.Allocation=Some row.Site && copy.CountOperand.Reference=row.Count &&
                                         count.Range=ValueRange.Bounded(0I,0I) && copy.CountCarrier.Range=ValueRange.Bounded(0I,0I) &&
                                         copy.Read.IsNone && copy.Write.IsNone -> ()
              | _ -> yield defect part row.Site "The empty snapshot lacks its exact zero-count private copy and producer incidence."
              let current = memory.Operations.Values |> Seq.exists(function
                  | MemoryWitnessOperation.StringView view when view.Declaration=row.Declaration ->
                      view.Checked |> Option.exists(fun construction ->
                          construction.Owner=row.Owner && construction.Snapshot=row.Snapshot && construction.Returned.IsSome)
                  | _ -> false)
              if not current then
                  yield defect part row.Site "The empty snapshot lacks its exact checked owner and octet declaration." ]
        let returnedString part (construction: CheckedStringConstruction) (row: MemoryCheckedResultLifetime) =
            let node id = revision.Nodes.TryFind id
            let kind id = node id |> Option.map _.Kind
            let sameActual id =
                List.contains id row.Uses &&
                revision.Emission.Callable.AliasTargets.TryFind id=Some row.Application
            // Match lowering publishes this exact annotation operand. Check
            // that stored relation; do not extend the callable alias map or
            // search for another origin in this passive contract reader.
            let annotatedActual unionType id =
                List.contains id row.Uses &&
                match node id with
                | Some {Kind=SemanticKind.TypeAnnotation(actual,declared);Children=[operand];Type=held} ->
                    actual=row.Actual && operand=actual && declared=unionType && held=unionType
                | _ -> false
            let savedResult original (cleanup: NodeId list) sequence =
                let payloadPrefix binding =
                    match node binding,kind row.SomeUse with
                    | Some {Kind=SemanticKind.Binding(_,false,false,_);Children=[projection]},Some(SemanticKind.Application(_, [payload])) ->
                        match kind projection,kind payload with
                        | Some(SemanticKind.DUEliminate(actual,1,"ValueSome",_)),Some(SemanticKind.VarRef(_,Some definition)) ->
                            actual=row.Actual && definition=binding
                        | _ -> false
                    | _ -> false
                let held =
                    match kind sequence with
                    | Some(SemanticKind.Sequential [binding;inner]) when cleanup.Length=2 && payloadPrefix binding -> inner
                    | _ -> sequence
                match kind held with
                | Some(SemanticKind.Sequential items) when items.Length=cleanup.Length+2 ->
                    let saved, result = List.head items, List.last items
                    let ordered = items |> List.skip 1 |> List.take cleanup.Length
                    match node saved, kind result with
                    | Some {Kind=SemanticKind.Binding(_,false,false,_);Children=[value]}, Some(SemanticKind.VarRef(_,Some binding)) ->
                        value=original && binding=saved && ordered=cleanup
                    | _ -> false
                | _ -> false
            let intrinsic site value name =
                match kind site with
                | Some(SemanticKind.Application(callee,[actual])) when actual=value ->
                    match kind callee with
                    | Some(SemanticKind.Intrinsic info) -> info.Module=IntrinsicModule.String && info.Operation=name
                    | _ -> false
                | _ -> false
            [ for id in [row.Application;row.Callee;row.Declaration;row.Implementation;row.Argument;row.Formal;row.Body
                         row.Caller;row.Actual;row.Elimination;row.SomeUse;row.NoneUse;row.SomeBackingRetirement
                         row.SomeCarrierRetirement;row.NoneCarrierRetirement] @ row.Uses do
                  yield! body part id
              if row.Policy.Model<>"Standard" || System.String.IsNullOrWhiteSpace row.Policy.ProjectPath ||
                 row.Policy.SourceVersion.Length<>64 || row.MaximumLiveBytes<=0L || row.Uses.IsEmpty ||
                 row.Uses.Length<>(row.Uses |> List.distinct |> List.length) then
                  yield defect part construction.Owner "Returned checked text lacks its captured policy, positive logical budget or exact use inventory."
              match kind row.Application,kind row.Callee,node row.Declaration,kind row.Implementation,kind row.Caller with
              | Some(SemanticKind.Application(callee,[argument])),Some(SemanticKind.VarRef(_,Some declaration)),
                Some {Kind=SemanticKind.Binding(_,false,false,_);Children=[implementation]},
                Some(SemanticKind.Lambda([(_,_,formal)],returned,[],_,_)),Some(SemanticKind.Lambda _)
                  when callee=row.Callee && argument=row.Argument && declaration=row.Declaration && implementation=row.Implementation &&
                       formal=row.Formal && returned=row.Body && row.Body=construction.Owner -> ()
              | _ -> yield defect part construction.Owner "Returned checked text changed its exact helper application, declaration, formal or returned construction."
              match kind row.SomeUse with
              | Some(SemanticKind.Application(callee,[_])) ->
                  match kind callee with
                  | Some(SemanticKind.Intrinsic info) when info.Module=IntrinsicModule.String && info.Operation="length" -> ()
                  | _ -> yield defect part row.SomeUse "The returned checked-text consumer is not its exact source String.length operation."
              | _ -> yield defect part row.SomeUse "The returned checked-text consumer lost its source application."
              match kind row.Elimination with
              | Some(SemanticKind.CaseElimination(actual,[some;fallback])) when actual=row.Actual && sameActual actual &&
                  some.Guard.IsNone && fallback.Guard.IsNone ->
                  match some.Pattern,fallback.Pattern with
                  | Pattern.Union("ValueSome",1,Some Pattern.Wildcard,unionType),Pattern.Wildcard
                      when revision.Emission.Numeric.SourceTypes.TryFind construction.Success=Some unionType ->
                      if not(savedResult row.SomeUse [row.SomeBackingRetirement;row.SomeCarrierRetirement] some.Body) then
                          yield defect part construction.Owner "Returned checked text lost scalar-before-cleanup ordering on its exact Some arm."
                      match kind fallback.Body with
                      | Some(SemanticKind.Sequential [check;noneCase]) ->
                          match revision.Emission.Storage.Requirements.TryFind check,kind noneCase with
                          | Some held,Some(SemanticKind.CaseElimination(noneActual,[none]))
                              when (sameActual noneActual || annotatedActual unionType noneActual) && none.Guard.IsNone ->
                              yield! requirement (part+".NoneRequirement") held
                              if held.Site<>check || held.Frontier<>fallback.Body || held.Continuation<>noneCase ||
                                 held.PatternTest<>Some held.Condition || revision.Emission.Storage.PatternRequirements.TryFind noneCase<>Some check then
                                  yield defect part noneCase "The None arm lost its exact existing pattern requirement and continuation."
                              match none.Pattern,kind held.Condition with
                              | Pattern.Union("ValueNone",0,None,noneType),Some(SemanticKind.CaseElimination(testActual,[matched;otherwise]))
                                  when noneType=unionType && testActual=noneActual && matched.Guard.IsNone && otherwise.Guard.IsNone ->
                                  match matched.Pattern,otherwise.Pattern,kind matched.Body,kind otherwise.Body with
                                  | Pattern.Union("ValueNone",0,None,testType),Pattern.Wildcard,
                                    Some(SemanticKind.Literal(NativeLiteral.Bool true)),Some(SemanticKind.Literal(NativeLiteral.Bool false)) when testType=unionType -> ()
                                  | _ -> yield defect part noneCase "The None requirement does not test its exact native case and boolean alternatives."
                                  if not(savedResult row.NoneUse [row.NoneCarrierRetirement] none.Body) then
                                      yield defect part noneCase "Returned checked text lost scalar-before-cleanup ordering on its exact None arm."
                              | _ -> yield defect part noneCase "Returned checked text changed its exact None case or pattern requirement."
                          | _ -> yield defect part construction.Owner "Returned checked text lacks its exact None elimination and current requirement."
                      | _ -> yield defect part construction.Owner "Returned checked text changed its exact guarded None continuation."
                  | _ -> yield defect part construction.Owner "Returned checked text changed the native case selected for caller cleanup."
              | _ -> yield defect part construction.Owner "Returned checked text lacks its exact two-arm caller elimination."
              let backingTarget =
                  match memory.Operations.TryFind construction.Validation with
                  | Some(MemoryWitnessOperation.Utf8Validation {Storage=MemoryCheckedSnapshotStorage.Empty _}) -> MemoryCheckedRetirementTarget.EmptyBacking
                  | _ -> MemoryCheckedRetirementTarget.Backing
              for site,target in [row.SomeBackingRetirement,backingTarget
                                  row.SomeCarrierRetirement,MemoryCheckedRetirementTarget.Carrier
                                  row.NoneCarrierRetirement,MemoryCheckedRetirementTarget.Carrier] do
                  match memory.Operations.TryFind site with
                  | Some(MemoryWitnessOperation.CheckedResultRetirement cleanup) when cleanup.Site=site && cleanup.Target=target && cleanup.Construction=construction ->
                      let expected = if target=MemoryCheckedRetirementTarget.Carrier then "retireCheckedCarrier" else "retireCheckedBacking"
                      if not(intrinsic site cleanup.Value expected) || (target=MemoryCheckedRetirementTarget.Carrier && cleanup.Value<>row.Actual) then
                          yield defect part site "Returned checked-text cleanup names a different actual caller value or operation."
                  | _ -> yield missingRow part "exact source-authored caller cleanup" site
              match memory.Operations.TryFind construction.Validation with
              | Some(MemoryWitnessOperation.Utf8Validation validation) when storageCurrent construction validation.Storage ->
                  let capacities =
                      match validation.Storage with
                      | MemoryCheckedSnapshotStorage.Allocated allocation when allocation.MinimumCount>0I &&
                          allocation.Residence=MemoryResidence.Heap(row.Application,row.Space) -> capacityValues allocation.Participants
                      | MemoryCheckedSnapshotStorage.Empty _ ->
                          [construction.Success;construction.Failure] |> List.collect(fun site ->
                              match memory.Operations.TryFind site with
                              | Some(MemoryWitnessOperation.ConstructedValue value) when value.Residence=MemoryResidence.Heap(row.Application,row.Space) ->
                                  match revision.Emission.Numeric.Layouts.TryFind value.SourceType with
                                  | Some(SettledLayout.Union(_,_,Some bytes,_)) when int64 bytes=row.MaximumLiveBytes ->
                                      capacityValues (Set.singleton value.Capacity)
                                  | _ -> []
                              | _ -> []) |> List.distinct
                      | _ -> []
                  match capacities,revision.CurrentClaims.TryFind row.Capacity,revision.ObligationSources.TryFind row.Capacity with
                  | [capacity],Some {Body=ObligationBody.CapacityFits(bytes,available)},Some support
                      when bytes=row.MaximumLiveBytes && available=capacity &&
                           [row.Application;row.Platform;row.Space] |> List.forall (fun id -> support |> List.exists (List.contains id)) -> ()
                  | _ -> yield defect part construction.Owner "Returned checked text lost its current combined live-byte capacity claim."
              | _ -> yield defect part construction.Owner "Returned checked text requires its exact allocated or affirmative empty snapshot." ]
        let checkedString part (row:CheckedStringConstruction) =
            let kind id = revision.Nodes.TryFind id |> Option.map _.Kind
            let operation id name =
                match kind id with
                | Some(SemanticKind.Application(fn,[actual])) when actual=row.Snapshot ->
                    match kind fn with
                    | Some(SemanticKind.Intrinsic info) -> info.Module=IntrinsicModule.String && info.Operation=name
                    | _ -> false
                | _ -> false
            [ for id in [row.Owner;row.Input;row.Snapshot;row.Length;row.Validation;row.Decision;row.Text;row.Success;row.Failure;row.Retirement] do
                  yield! body part id
              if row.Validator<>"RFC3629-v1" || not(operation row.Validation "validateUtf8") ||
                 not(operation row.Text "fromBytes") || not(operation row.Retirement "retireSnapshot") then
                  yield defect part row.Owner "The checked text validator/view/retirement does not name the exact private snapshot and validator contract."
              match kind row.Success,kind row.Failure,kind row.Decision with
              | Some(SemanticKind.DUConstruct("ValueSome",1,Some text,None)),Some(SemanticKind.DUConstruct("ValueNone",0,None,None)),
                Some(SemanticKind.IfThenElse(guard,success,Some failed)) when text=row.Text && guard=row.Validation && success=row.Success ->
                  match kind failed with
                  | Some(SemanticKind.Sequential [retirement;failure]) when retirement=row.Retirement && failure=row.Failure -> ()
                  | _ -> yield defect part row.Owner "The checked text failure branch lost its exact discard-before-ValueNone relation."
              | _ -> yield defect part row.Owner "The checked text native cases are not selected by their exact validation outcome."
              for site in [row.Success;row.Failure] do
                  match memory.Operations.TryFind site with
                  | Some(MemoryWitnessOperation.ConstructedValue storage) when storage.Site=site && storage.Owner=row.Owner && storage.Construction=row &&
                      revision.Emission.Numeric.SourceTypes.TryFind site=Some storage.SourceType &&
                      checkedResidence row storage.Residence -> ()
                  | _ -> yield missingRow part "exact source-authorized checked native-case storage" site
              match memory.Operations.TryFind row.Text with
              | Some(MemoryWitnessOperation.StringView view) when view.Checked=Some row && view.Owner=row.Owner && view.Source=row.Snapshot -> ()
              | _ -> yield missingRow part "exact current checked string view" row.Text
              match memory.Operations.TryFind row.Validation,memory.Operations.TryFind row.Retirement with
              | Some(MemoryWitnessOperation.Utf8Validation validation),Some(MemoryWitnessOperation.SnapshotRetirement retirement)
                  when validation.Construction=row && retirement.Construction=row && validation.Storage=retirement.Storage -> ()
              | _ -> yield missingRow part "exact current validator and retirement operations" row.Owner
              for returned in Option.toList row.Returned do yield! returnedString (part+".Returned") row returned ]
        [ for KeyValue(key, operation) in memory.Operations do
              let site =
                  match operation with
                  | MemoryWitnessOperation.Region row -> row.Site
                  | MemoryWitnessOperation.BufferExtent row -> row.Site
                  | MemoryWitnessOperation.ArrayExtent row -> row.Site
                  | MemoryWitnessOperation.ArrayAccess row -> row.Site
                  | MemoryWitnessOperation.ArrayLiteral row -> row.Site
                  | MemoryWitnessOperation.LocalScalar row -> row.Site
                  | MemoryWitnessOperation.ArrayAllocation row -> row.Site
                  | MemoryWitnessOperation.Address row -> row.Site
                  | MemoryWitnessOperation.StringView row -> row.Site
                  | MemoryWitnessOperation.Utf8Validation row -> row.Site
                  | MemoryWitnessOperation.SnapshotRetirement row -> row.Site
                  | MemoryWitnessOperation.ConstructedValue row -> row.Site
                  | MemoryWitnessOperation.CheckedResultRetirement row -> row.Site
                  | MemoryWitnessOperation.EmptySnapshot row -> row.Site
                  | MemoryWitnessOperation.ReadOnlyArrayView row -> row.Site
              if key <> site then yield defect "Emission.Memory.Operations.Site" key "A memory operation is filed under a different site."
              yield! body "Emission.Memory.Operations.Site" site
              match operation with
              | MemoryWitnessOperation.Region row ->
                  let part = "Emission.Memory.Operations.Region"
                  let region = revision.Codata.RegionAllocations.TryFind row.Region
                  let extent = int64 row.Length * int64 row.ElementBytes
                  let geometry = row.Length>0 && row.ElementBytes>0 && row.Alignment>0
                                 && row.Alignment &&& (row.Alignment-1)=0 && row.Offset>=0L
                                 && row.Capacity<=int64 System.Int32.MaxValue
                                 && row.Offset % int64 row.Alignment=0L && extent<=row.Capacity-row.Offset
                  if not geometry then yield defect part row.Site "Region storage has invalid extent, alignment or reservation bounds."
                  let operandsMatch =
                      match row.Kind,intrinsic Set.empty row.Site [] with
                      | MemoryRegionKind.Create,Some("Region.create",[_]) -> row.Operand.IsNone && row.Source.IsNone && row.Count.IsNone && row.CopyOwner.IsNone
                      | MemoryRegionKind.Release,Some("Region.release",[region]) -> row.Operand=Some region && row.Source.IsNone && row.Count.IsNone && row.CopyOwner.IsNone
                      | MemoryRegionKind.RetireCopy,Some("Region.retireCopy",[value]) -> row.Operand=Some value && row.Source.IsNone && row.Count.IsNone && row.CopyOwner.IsSome
                      | MemoryRegionKind.Allocate,Some("Region.alloc",[region;count]) -> row.Operand=Some region && row.Source.IsNone && row.Count=Some count && row.CopyOwner.IsNone
                      | MemoryRegionKind.CopyOut,Some("Region.copyOut",[source;count]) -> row.Operand.IsNone && row.Source=Some source && row.Count=Some count && row.CopyOwner=Some row.Site
                      | MemoryRegionKind.CopyTo,Some("Region.copyTo",[source;region;count]) -> row.Operand=Some region && row.Source=Some source && row.Count=Some count && row.CopyOwner.IsNone
                      | _ -> false
                  if not operandsMatch then yield defect part row.Site "Region memory operands differ from their exact source application."
                  match row.Count with
                  | Some count ->
                      let countMatches = revision.Emission.Numeric.Values.TryFind count |> Option.exists (fun carrier ->
                          carrier.Range=ValueRange.Bounded(bigint row.Length,bigint row.Length))
                      let elementMatches = revision.Emission.Numeric.Elements.TryFind row.Site=Some row.Element
                      let widthMatches =
                          match row.Element with
                          | SettledSlot.Integer(bits,_) -> bits>0 && bits%8=0 && row.ElementBytes=bits/8
                          | SettledSlot.Bool -> row.ElementBytes=1
                          | SettledSlot.Char -> row.ElementBytes=4
                          | SettledSlot.Real bits -> row.ElementBytes=bits/8
                          | _ -> false
                      if not(countMatches && elementMatches && widthMatches) then
                          yield defect part row.Site "Region reservation differs from its exact numeric count or settled element layout."
                  | None -> ()
                  if row.Kind=MemoryRegionKind.Allocate || row.Kind=MemoryRegionKind.CopyTo then
                      for other in memory.Operations.Values do
                          match other with
                          | MemoryWitnessOperation.Region other when other.Site<>row.Site && other.Region=row.Region
                              && (other.Kind=MemoryRegionKind.Allocate || other.Kind=MemoryRegionKind.CopyTo)
                              && row.Offset<other.Offset+int64 other.Length*int64 other.ElementBytes && other.Offset<row.Offset+extent ->
                              yield defect part row.Site "Distinct source region reservations overlap."
                          | _ -> ()
                  let matching =
                      region |> Option.exists (fun owner ->
                          (row.Kind=MemoryRegionKind.CopyOut || row.Kind=MemoryRegionKind.RetireCopy || owner.SpacePlacement=row.Space) &&
                          (row.Kind=MemoryRegionKind.CopyOut || row.Kind=MemoryRegionKind.RetireCopy || owner.Capacity=row.Capacity) &&
                          match row.Kind with
                          | MemoryRegionKind.Create -> row.Site=owner.Region && row.Operand.IsNone && row.Source.IsNone && row.Count.IsNone && row.Offset=0L && extent=owner.Capacity
                          | MemoryRegionKind.Release -> row.Operand.IsSome && row.Source.IsNone && row.Count.IsNone && owner.ScopeExitReleases |> List.exists (fun (_,site) -> site=row.Site)
                          | MemoryRegionKind.RetireCopy ->
                              row.CopyOwner |> Option.bind revision.Codata.RegionCopyEndpoints.TryFind |> Option.exists(fun copy ->
                                  copy.SourceRegion=row.Region && copy.Kind=RegionCopyKind.CopyOut &&
                                  copy.Returned |> Option.exists(fun life -> life.Space=row.Space && life.Retirements |> List.exists(fun (_,site) -> site=row.Site)))
                          | MemoryRegionKind.Allocate -> row.Operand.IsSome && row.Source.IsNone && row.Count.IsSome && List.contains row.Site owner.AllocatedValues
                          | MemoryRegionKind.CopyOut | MemoryRegionKind.CopyTo ->
                              revision.Codata.RegionCopyEndpoints.TryFind row.Site |> Option.exists (fun copy ->
                                  Some copy.SourceView=row.Source && copy.DestinationStorage=row.Site && row.Count.IsSome
                                  && extent<=copy.SourceByteExtent && extent<=copy.DestinationCapacity
                                  && (if row.Kind=MemoryRegionKind.CopyOut then copy.Kind=RegionCopyKind.CopyOut && row.Operand.IsNone && copy.SourceRegion=row.Region
                                      else copy.Kind=RegionCopyKind.CopyTo && row.Operand.IsSome && copy.DestinationRegion=Some row.Region)))
                  if not matching then yield defect part row.Site "Region storage differs from its source allocation, release or copy endpoint account."
                  match row.CopyOwner |> Option.bind revision.Codata.RegionCopyEndpoints.TryFind with
                  | Some copy when row.Kind=MemoryRegionKind.CopyOut || row.Kind=MemoryRegionKind.RetireCopy ->
                      match copy.Returned with
                      | Some life ->
                          if life.Space<>row.Space || life.Retirements.IsEmpty || life.Policy.Model<>"Standard" || life.Policy.SourceVersion.Length<>64 then
                              yield defect part row.Site "Independent region copy lacks its current residence, policy or retirement."
                          let node id = revision.Nodes.TryFind id
                          let rec scope seen id =
                              if Set.contains id seen then None else
                              match node id |> Option.bind _.Parent |> Option.bind node with
                              | Some {Kind=SemanticKind.Lambda(_,body,_,_,_)} -> Some body
                              | Some parent -> scope (Set.add id seen) parent.Id
                              | None -> None
                          let rec straight seen id =
                              if id=life.Caller then (match node id with Some {Kind=SemanticKind.Sequential _} -> true | _ -> false)
                              elif Set.contains id seen then false else
                              match node id with
                              | Some ({Kind=SemanticKind.Application _} as current)
                              | Some ({Kind=SemanticKind.Binding(_,false,_,_)} as current)
                              | Some ({Kind=SemanticKind.TypeAnnotation _} as current)
                              | Some ({Kind=SemanticKind.Sequential _} as current) -> current.Parent |> Option.exists(straight (Set.add id seen))
                              | _ -> false
                          let retirements=life.Retirements |> List.map snd |> Set.ofList
                          let retirementOperands=retirements |> Seq.choose(fun id ->
                              match intrinsic Set.empty id [] with Some("Region.retireCopy",[operand]) -> Some operand | _ -> None) |> Set.ofSeq
                          let rec aliases (family:Set<NodeId>) =
                              let next=revision.Nodes.Values |> Seq.fold(fun held current ->
                                  let input=match current.Kind,current.Children with
                                            | SemanticKind.VarRef(_,Some value),_ | SemanticKind.TypeAnnotation(value,_),_ -> Some value
                                            | SemanticKind.Binding(_,false,_,_),[value] -> Some value
                                            | _ -> None
                                  if input |> Option.exists family.Contains then Set.add current.Id held else held) family
                              if next=family then family else aliases next
                          let actualUses=Set.difference (aliases (Set.singleton life.Application)) retirementOperands
                          let allowed id =
                              scope Set.empty id=Some life.Caller &&
                              (id=life.Application || node id |> Option.bind _.Parent |> Option.bind node |> Option.exists(fun parent ->
                                  if actualUses.Contains parent.Id then true else
                                  match parent.Kind with
                                  | SemanticKind.Sequential _ -> node id |> Option.exists(fun value -> match value.Kind with SemanticKind.Binding _ -> true | _ -> false)
                                  | SemanticKind.IndexGet(buffer,_) | SemanticKind.IndexSet(buffer,_,_) -> buffer=id
                                  | _ -> match intrinsic Set.empty parent.Id [] with Some("Array.length",[buffer]) -> buffer=id | _ -> false))
                          let tails=life.Retirements |> List.map fst |> Set.ofList
                          let rec exits seen id =
                              if Set.contains id seen then Set.empty
                              elif tails.Contains id then Set.singleton id
                              else
                              let seen=Set.add id seen
                              match node id with
                              | Some {Kind=SemanticKind.Sequential items} when not items.IsEmpty -> exits seen (List.last items)
                              | Some {Kind=SemanticKind.IfThenElse(_,yes,Some no)} -> Set.union (exits seen yes) (exits seen no)
                              | Some {Kind=SemanticKind.Match(_,cases)} when not cases.IsEmpty -> cases |> List.map(fun arm -> exits seen arm.Body) |> Set.unionMany
                              | Some {Kind=SemanticKind.CaseElimination(_,arms)} when not arms.IsEmpty -> arms |> List.map(fun arm -> exits seen arm.Body) |> Set.unionMany
                              | _ -> Set.singleton id
                          let implementation =
                              match node life.Application with
                              | Some {Kind=SemanticKind.Application _} -> revision.Emission.Callable.Calls.TryFind life.Application |> Option.map _.Implementation
                              | _ -> None
                          if not(straight Set.empty life.Application) || implementation<>Some life.Implementation ||
                             scope Set.empty copy.Site<>(node life.Implementation |> Option.bind(fun value -> match value.Kind with SemanticKind.Lambda(_,body,[],_,_) -> Some body | _ -> None)) ||
                             actualUses<>life.Uses || not(Set.forall allowed actualUses) || exits Set.empty life.Caller<>tails ||
                             life.Retirements.Length<>tails.Count || retirements.Count<>tails.Count then
                              yield defect part row.Site "Independent copy lost its exact helper, caller use closure or complete exit retirement."
                          match revision.Nodes.TryFind life.Binding with
                          | Some {Kind=SemanticKind.Binding(_,false,_,_);Children=[application]} when application=life.Application -> ()
                          | _ -> yield defect part row.Site "Independent-copy result lost its exact receiving binding."
                          for tail,retirement in life.Retirements do
                              match revision.Nodes.TryFind tail,intrinsic Set.empty retirement [] with
                              | Some {Kind=SemanticKind.Sequential[saved;released;result]},Some("Region.retireCopy",[operand]) when released=retirement ->
                                  match revision.Nodes.TryFind saved,revision.Nodes.TryFind result,revision.Nodes.TryFind operand with
                                  | Some {Kind=SemanticKind.Binding(_,false,_,_);Children=[_]},Some {Kind=SemanticKind.VarRef(_,Some binding)},
                                    Some {Kind=SemanticKind.VarRef(_,Some actual)} when binding=saved && actual=life.Binding -> ()
                                  | _ -> yield defect part retirement "Copy retirement must follow its saved scalar result and consume the received array."
                              | _ -> yield defect part retirement "Copy retirement lost its exact caller exit ordering."
                      | None when row.Kind=MemoryRegionKind.RetireCopy -> yield defect part row.Site "Copy retirement has no source lifetime account."
                      | None -> ()
                  | _ when row.Kind=MemoryRegionKind.CopyOut || row.Kind=MemoryRegionKind.RetireCopy ->
                      yield defect part row.Site "Independent copy lost its endpoint identity."
                  | _ -> ()
                  let imports=revision.Emission.Boundary.Imports
                  let importQualifiedName (imported: BoundaryImport) =
                      let bindingName =
                          match imported.DeclarationFacts.TryFind imported.Binding with
                          | Some { Form = "binding"; Text = [name] } -> Some name
                          | _ ->
                              match revision.Nodes.TryFind imported.Binding with
                              | Some { Kind = SemanticKind.Binding(name, _, _, _) } -> Some name
                              | _ -> None
                      match revision.SourceReadings.ContextHeaders.TryFind imported.Scope, bindingName with
                      | Some header, Some name ->
                          Some (match header.Name with "" -> name | prefix -> prefix + "." + name)
                      | _ -> None
                  let rec valueWithIdIn (facts: Map<NodeId, BoundaryDeclarationFact>) seen id =
                      if Set.contains id seen then None else
                      let seen=Set.add id seen
                      match facts.TryFind id with
                      | Some {Form=("reference"|"annotation"|"quotation");References=[next]} -> valueWithIdIn facts seen next
                      | Some {Form="binding";Numbers=[zero;_];References=[next]} when zero=0I -> valueWithIdIn facts seen next
                      | Some fact -> Some(id,fact,seen)
                      | None -> None
                  let valueWithId seen id = valueWithIdIn row.Declarations seen id
                  let value seen id = valueWithId seen id |> Option.map (fun (_,fact,_) -> fact)
                  let placementName () =
                      region |> Option.bind (fun owner ->
                          match valueWithId Set.empty owner.SpacePlacement with
                          | Some (_, placement, visited)
                              when placement.Form = "record" && placement.Numbers.IsEmpty
                                   && placement.References.Length >= placement.Text.Length
                                   && (Set.ofList placement.Text).Count = placement.Text.Length ->
                              let knownType =
                                  match placement.SourceType with
                                  | TypeIdentity.Error _ -> false
                                  | _ -> true
                              let prefix = List.take placement.Text.Length placement.References
                              let tail = List.skip placement.Text.Length placement.References
                              let shapeOk =
                                  match tail with
                                  | [] -> true
                                  | [ copySource ] ->
                                      match valueWithId visited copySource with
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
                                  match List.zip placement.Text prefix |> List.filter (fun (k, _) -> k = "Name") with
                                  | [ ("Name", nameId) ] ->
                                      match valueWithId visited nameId with
                                      | Some (_, { Form = "string"; Text = [spaceName]; Numbers = []; References = [] }, _) ->
                                          Some spaceName
                                      | _ -> None
                                  | _ -> None
                          | _ -> None)
                  let regionDescriptorFields =
                      Set.ofList
                          [ "Space"; "EscapeSpace"; "Acquire"; "Release"; "FailureAction"
                            "Address"; "Protection"; "Flags"; "FileDescriptor"; "Offset"; "FailureValue"; "ReleaseSuccess" ]
                  let descriptorFieldString (facts: Map<NodeId, BoundaryDeclarationFact>) (fields: (string * NodeId) list) fieldName =
                      fields |> List.tryPick (fun (k, id) ->
                          if k <> fieldName then None
                          else
                              match valueWithIdIn facts Set.empty id with
                              | Some (_, { Form = "string"; Text = [text]; Numbers = []; References = [] }, _) -> Some text
                              | _ -> None)
                  let declaredDescriptorSpace (facts: Map<NodeId, BoundaryDeclarationFact>) (fact: BoundaryDeclarationFact) =
                      if fact.Form = "record" && fact.Numbers.IsEmpty && fact.Text.Length = fact.References.Length
                         && regionDescriptorFields.IsSubsetOf(Set.ofList fact.Text) then
                          descriptorFieldString facts (List.zip fact.Text fact.References) "Space"
                      else None
                  let declaredDescriptorContract (facts: Map<NodeId, BoundaryDeclarationFact>) (fact: BoundaryDeclarationFact) =
                      if fact.Form = "record" && fact.Numbers.IsEmpty && fact.Text.Length = fact.References.Length
                         && regionDescriptorFields.IsSubsetOf(Set.ofList fact.Text) then
                          let fields = List.zip fact.Text fact.References
                          match descriptorFieldString facts fields "Space",
                                descriptorFieldString facts fields "Acquire",
                                descriptorFieldString facts fields "Release" with
                          | Some spaceName, Some acquireName, Some releaseName -> Some (spaceName, acquireName, releaseName)
                          | _ -> None
                      else None
                  match row.Runtime with
                  | None ->
                      match placementName () with
                      | None ->
                          yield defect part row.Site "Region runtime space does not match a unique immutable allocation placement Name."
                      | Some placedSpace ->
                          let matchingDeclaredInRow =
                              row.Declarations.Values |> Seq.exists (fun fact -> declaredDescriptorSpace row.Declarations fact = Some placedSpace)
                          let matchingSiblingRuntime =
                              memory.Operations.Values |> Seq.exists (function
                                  | MemoryWitnessOperation.Region other ->
                                      other.Runtime |> Option.exists (fun rt -> rt.Contract.Space = placedSpace)
                                  | _ -> false)
                          let importNames =
                              imports.Values
                              |> Seq.choose (fun imp -> importQualifiedName imp |> Option.map (fun name -> name, imp.Identity))
                              |> Seq.toList
                          let matchingDeclaredInImports =
                              imports.Values |> Seq.exists (fun imp ->
                                  imp.DeclarationFacts.Values |> Seq.exists (fun fact ->
                                      match declaredDescriptorContract imp.DeclarationFacts fact with
                                      | Some (spaceName, acquireName, releaseName) when spaceName = placedSpace ->
                                          let acqIds = importNames |> List.choose (fun (n, id) -> if n = acquireName then Some id else None)
                                          let relIds = importNames |> List.choose (fun (n, id) -> if n = releaseName then Some id else None)
                                          match acqIds, relIds with
                                          | [ acqId ], [ relId ] when acqId <> relId -> true
                                          | _ -> false
                                      | _ -> false))
                          if matchingDeclaredInRow || matchingSiblingRuntime || matchingDeclaredInImports then
                              yield defect part row.Site "Region runtime was withdrawn while its allocation placement matches a declared region runtime."
                  | Some runtime ->
                      let importSupport (imported: BoundaryImport) =
                          Set.intersect imported.Participants
                              (Set.add imported.Scope
                                  (Set.union (Set.ofSeq imported.SourceTypes.Keys) (Set.ofSeq imported.DeclarationFacts.Keys)))
                          |> Set.toList
                          |> List.sort
                      let rec factPath seen path id =
                          if Set.contains id seen then None else
                          let seen=Set.add id seen
                          let path=path @ [id]
                          match row.Declarations.TryFind id with
                          | None -> None
                          | Some fact ->
                              match fact.Form,fact.References with
                              | ("annotation"|"quotation"),[inner] -> factPath seen path inner
                              | "reference",[bindingId] ->
                                  match row.Declarations.TryFind bindingId with
                                  | Some {Form="binding";Numbers=[zero;_];References=[inner]} when zero=0I ->
                                      factPath seen (path @ [bindingId]) inner
                                  | _ -> None
                              | "application",[fnId;argId] ->
                                  match factPath seen path fnId with
                                  | Some({Form="intrinsic";Text=["Convert";_]},fnPath) -> factPath seen fnPath argId
                                  | _ -> Some(fact,path)
                              | _ -> Some(fact,path)
                      let descriptorBindings =
                          row.Declarations |> Map.toList |> List.choose (fun (bindingId, fact) ->
                              match fact.Form, fact.Numbers, fact.References with
                              | "binding", [zero; _], [child] when zero = 0I ->
                                  match factPath Set.empty [] child with
                                  | Some ({ Form = "record"; Numbers = []; Text = names; References = references } as record, path)
                                      when not path.IsEmpty && List.last path = runtime.Declaration && names.Length = references.Length
                                           && (path |> List.exists (fun id -> row.Declarations.TryFind id |> Option.exists (fun f -> f.Form = "quotation"))) ->
                                      let support =
                                          bindingId :: runtime.Declaration :: path
                                          @ (references |> List.collect (fun id ->
                                              match factPath Set.empty [] id with Some (_, p) -> p | None -> [id]))
                                          |> Set.ofList
                                      let immutable =
                                          support |> Set.forall (fun id ->
                                              match row.Declarations.TryFind id with
                                              | Some { Form = "binding"; Numbers = zero :: _ } when zero <> 0I -> false
                                              | Some _ -> true
                                              | None -> false)
                                      if immutable then Some (record, support |> Set.toList |> List.sort) else None
                                  | _ -> None
                              | _ -> None)
                      let importsMatched =
                          match imports.TryFind runtime.Acquire, imports.TryFind runtime.Release with
                          | Some acquireImport, Some releaseImport
                              when runtime.Acquire <> runtime.Release
                                   && acquireImport.Identity = runtime.Acquire
                                   && releaseImport.Identity = runtime.Release
                                   && importQualifiedName acquireImport = Some runtime.Contract.Acquire
                                   && importQualifiedName releaseImport = Some runtime.Contract.Release ->
                              Some (acquireImport, releaseImport)
                          | _ -> None
                      if importsMatched.IsNone then
                          yield defect part row.Site "Region runtime lost its exact generated import declarations."
                      match descriptorBindings with
                      | [ { Text = names; References = references }, descriptorNodes ] ->
                          let fields=List.zip names references
                          let field name = fields |> List.tryPick(fun (key,id) -> if key=name then value Set.empty id else None)
                          let str name expected = field name |> Option.exists(fun fact -> fact.Form="string" && fact.Text=[expected])
                          let rec integer id =
                              match value Set.empty id with
                              | Some {Form=("integer"|"unsigned-integer");Numbers=[value]} when value>=bigint System.Int64.MinValue && value<=bigint System.Int64.MaxValue -> Some(int64 value)
                              | Some {Form="application";References=[fn;operand]} ->
                                  match value Set.empty fn with
                                  | Some {Form="intrinsic";Text=[_;"op_UnaryNegation"]} -> integer operand |> Option.map (~-)
                                  | _ -> None
                              | _ -> None
                          let number name expected=fields |> List.tryPick(fun (key,id) -> if key=name then integer id else None)=Some expected
                          let contract=runtime.Contract
                          if not(str "Space" contract.Space && str "EscapeSpace" contract.EscapeSpace && str "Acquire" contract.Acquire && str "Release" contract.Release
                                 && str "FailureAction" contract.FailureAction && number "Address" contract.Address && number "Protection" contract.Protection
                                 && number "Flags" contract.Flags && number "FileDescriptor" contract.FileDescriptor && number "Offset" contract.Offset
                                 && number "FailureValue" contract.FailureValue && number "ReleaseSuccess" contract.ReleaseSuccess) then
                              yield defect part row.Site "Region runtime changed its exact source mapping contract."
                          let participantsOk =
                              match importsMatched with
                              | Some (acquireImport, releaseImport) ->
                                  let acquireNodes = importSupport acquireImport
                                  let releaseNodes = importSupport releaseImport
                                  let expectedRuntimeParticipants : Participant list =
                                      (descriptorNodes |> List.mapi (fun i id -> { Node = id; Role = ParticipantRole.RegionRuntimeDescriptor; Ordinal = i; Group = runtime.Declaration }))
                                      @ (acquireNodes |> List.mapi (fun i id -> { Node = id; Role = ParticipantRole.RegionRuntimeAcquire; Ordinal = i; Group = runtime.Acquire }))
                                      @ (releaseNodes |> List.mapi (fun i id -> { Node = id; Role = ParticipantRole.RegionRuntimeRelease; Ordinal = i; Group = runtime.Release }))
                                  not acquireNodes.IsEmpty && not releaseNodes.IsEmpty && runtime.Participants = expectedRuntimeParticipants
                              | None -> false
                          if not participantsOk then
                              yield defect part row.Site "Region runtime participants differ from the immutable descriptor and bounded acquire or release imports."
                          if placementName () <> Some contract.Space then
                              yield defect part row.Site "Region runtime space does not match a unique immutable allocation placement Name."
                          match row.CopyOwner |> Option.bind revision.Codata.RegionCopyEndpoints.TryFind |> Option.bind _.Returned with
                          | Some life ->
                              let selected =
                                  match value Set.empty life.Space with
                                  | Some {Form="record";Text=names;References=references} when names.Length=references.Length ->
                                      let spaceFields=List.zip names references
                                      let text name=spaceFields |> List.tryPick(fun (key,id) ->
                                          if key<>name then None else
                                          value Set.empty id |> Option.bind(fun value -> match value.Form,value.Text with "string",[text] -> Some text | _ -> None))
                                      let capacity=spaceFields |> List.tryPick(fun (key,id) -> if key="Capacity" then integer id else None)
                                      match text "Name",text "Kind",text "Access",capacity with
                                      | Some name,Some "heap",Some access,Some capacity when name=contract.EscapeSpace && access.Contains("w") -> Some capacity
                                      | _ -> None
                                  | _ -> None
                              let capacityBound = selected |> Option.exists(fun capacity ->
                                  row.Obligations |> List.exists(fun id ->
                                      match revision.CurrentClaims.TryFind id,revision.ObligationSources.TryFind id with
                                      | Some {Body=ObligationBody.CapacityFits(bytes,available)},Some sources ->
                                          bytes=row.Capacity && available=capacity && bytes>0L && bytes<=available &&
                                          [life.Application;life.Space] |> List.forall(fun source -> sources |> List.exists(List.contains source))
                                      | _ -> false))
                              if not capacityBound then yield defect part row.Site "Independent copy lost its declared writable heap capacity claim."
                              match row.Kind,row.CopyOwner |> Option.bind memory.Operations.TryFind with
                              | MemoryRegionKind.RetireCopy,Some(MemoryWitnessOperation.Region allocation)
                                  when allocation.Kind=MemoryRegionKind.CopyOut && allocation.Space=row.Space && allocation.Capacity=row.Capacity &&
                                       allocation.Length=row.Length && allocation.Element=row.Element && allocation.ElementBytes=row.ElementBytes -> ()
                              | MemoryRegionKind.RetireCopy,_ -> yield defect part row.Site "Copy retirement changed its originating allocation geometry."
                              | _ -> ()
                          | None -> ()
                      | _ -> yield defect part row.Site "Region runtime has no current source declaration."
                  for operand in Option.toList row.Operand @ Option.toList row.Source @ Option.toList row.Count do
                      yield! body (part+".Operand") operand
                  let expectedLayout =
                      ObligationBody.ContinuationLayout((if row.Offset=0L then [] else [0,int row.Offset,1]) @ [int row.Offset,row.Length*row.ElementBytes,row.Alignment],int (row.Offset+extent),row.Alignment)
                  let expectedCapacity = ObligationBody.CapacityFits(row.Offset+extent,row.Capacity)
                  let copyEndpoint =
                      if row.Kind=MemoryRegionKind.CopyOut || row.Kind=MemoryRegionKind.CopyTo then
                          revision.Codata.RegionCopyEndpoints.TryFind row.Site
                      else None
                  let lifetime = row.CopyOwner |> Option.bind revision.Codata.RegionCopyEndpoints.TryFind |> Option.bind _.Returned
                  let claimBody id = revision.CurrentClaims.TryFind id |> Option.map _.Body
                  let orderedObligationsOk =
                      match region with
                      | None -> false
                      | Some owner ->
                          let suffix = owner.Obligations @ (copyEndpoint |> Option.map (fun copy -> [copy.EscapeDischargeObligation]) |> Option.defaultValue [])
                          let checkBase = function
                              | layoutId :: capacityId :: rest ->
                                  claimBody layoutId = Some expectedLayout &&
                                  claimBody capacityId = Some expectedCapacity &&
                                  rest = suffix &&
                                  (rest |> List.forall revision.CurrentClaims.ContainsKey)
                              | _ -> false
                          match lifetime, row.Obligations with
                          | Some _, heapId :: tail ->
                              (match claimBody heapId with Some (ObligationBody.CapacityFits(bytes, available)) when bytes = row.Capacity && bytes > 0L && bytes <= available -> true | _ -> false) &&
                              checkBase tail
                          | None, ids -> checkBase ids
                          | _ -> false
                  if not orderedObligationsOk then
                      yield defect part row.Site "Region storage lacks its exact ordered layout, capacity or source obligations."
                  let participant group role ordinal occurrence : Participant =
                      { Node = occurrence; Role = role; Ordinal = ordinal; Group = group }
                  let atSite = participant row.Site
                  let expectedPorts =
                      match row.Kind, row.Operand, row.Source, row.Count, row.CopyOwner with
                      | MemoryRegionKind.Create, None, None, None, None -> Some []
                      | MemoryRegionKind.Allocate, Some handle, None, Some count, None ->
                          Some [ atSite ParticipantRole.RegionHandleOperand 0 handle
                                 atSite ParticipantRole.RegionElementCount 1 count ]
                      | MemoryRegionKind.Release, Some handle, None, None, None ->
                          Some [ atSite ParticipantRole.RegionHandleOperand 0 handle ]
                      | MemoryRegionKind.CopyOut, None, Some source, Some count, Some ownerSite when ownerSite = row.Site ->
                          Some [ atSite ParticipantRole.RegionCopySource 0 source
                                 atSite ParticipantRole.RegionElementCount 1 count ]
                      | MemoryRegionKind.CopyTo, Some handle, Some source, Some count, None ->
                          Some [ atSite ParticipantRole.RegionCopySource 0 source
                                 atSite ParticipantRole.RegionHandleOperand 1 handle
                                 atSite ParticipantRole.RegionElementCount 2 count ]
                      | MemoryRegionKind.RetireCopy, Some retired, None, None, Some copySite ->
                          match intrinsic Set.empty copySite [] with
                          | Some("Region.copyOut", [_; copyCount]) ->
                              Some [ atSite ParticipantRole.RegionRetiredValue 0 retired
                                     participant copySite ParticipantRole.RegionElementCount 1 copyCount ]
                          | _ -> None
                      | _ -> None
                  let expectedParticipants =
                      match region, expectedPorts with
                      | Some owner, Some ports ->
                          Some (
                              [ atSite ParticipantRole.Site 0 row.Site
                                atSite ParticipantRole.RegionOwner 0 row.Region
                                atSite ParticipantRole.RegionAllocationSpace 0 owner.SpacePlacement ]
                              @ owner.Participants
                              @ ports
                              @ [ atSite ParticipantRole.RegionStorageSpace 0 row.Space ]
                              @ (row.CopyOwner |> Option.map (atSite ParticipantRole.RegionCopyOwner 0) |> Option.toList)
                              @ (row.Declarations |> Map.toList |> List.map (fst >> atSite ParticipantRole.RegionDeclaration 0))
                              @ (row.Obligations |> List.mapi (atSite ParticipantRole.RegionProof)))
                      | _ -> None
                  if expectedParticipants <> Some row.Participants then
                      yield defect part row.Site "Region participants differ from the reached source ports, ownership groups or ordered obligations."
              | MemoryWitnessOperation.BufferExtent row ->
                  yield! body "Emission.Memory.Operations.BufferExtent.Source" row.Source
                  yield! scalarRow revision "Emission.Memory.Operations.BufferExtent.Result" row.Site row.Result
                  if revision.Emission.Boundary.StringExtents.TryFind row.Extent.Site <> Some row.Extent then
                      yield missingRow "Emission.Memory.Operations.BufferExtent.Extent" "Emission.Boundary.StringExtents with the exact extent" row.Extent.Site
              | MemoryWitnessOperation.ArrayExtent row ->
                  yield! body "Emission.Memory.Operations.ArrayExtent.Source" row.Source
                  yield! scalarRow revision "Emission.Memory.Operations.ArrayExtent.Result" row.Site row.Result
              | MemoryWitnessOperation.ArrayAccess row -> yield! access "Emission.Memory.Operations.ArrayAccess" row
              | MemoryWitnessOperation.ReadOnlyArrayView row ->
                  let part = "Emission.Memory.Operations.ReadOnlyArrayView"
                  yield! body (part + ".Source") row.Source
                  let incidence =
                      match revision.Nodes.TryFind row.Site with
                      | Some { Kind = SemanticKind.Application(callee, [source]); Children = children }
                          when source = row.Source && children = [callee; source] ->
                          match revision.Nodes.TryFind callee with
                          | Some { Kind = SemanticKind.Intrinsic { Module = IntrinsicModule.Array; FullName = "ReadOnlyView.ofArray" } } ->
                              let expectedParticipants : Participant list =
                                  [ { Node = row.Site; Role = ParticipantRole.Site; Ordinal = 0; Group = row.Site }
                                    { Node = callee; Role = ParticipantRole.ReadOnlyViewCallee; Ordinal = 0; Group = row.Site }
                                    { Node = source; Role = ParticipantRole.ReadOnlyViewArraySource; Ordinal = 0; Group = row.Site } ]
                              row.Participants = expectedParticipants
                          | _ -> false
                      | _ -> false
                  let carriers =
                      revision.Emission.Numeric.OccurrenceRepresentations.TryFind row.Source = Some(Ok row.SourceCarrier) &&
                      revision.Emission.Numeric.OccurrenceRepresentations.TryFind row.Site = Some(Ok row.ResultCarrier) &&
                      (match row.SourceCarrier, row.ResultCarrier with
                       | ValueRepresentation.Buffer(_, element), ValueRepresentation.Buffer(None, target) -> element = target
                       | _ -> false)
                  if not incidence || not carriers then
                      yield defect part row.Site "The read-only array view differs from its exact source operand or descriptor carriers."
              | MemoryWitnessOperation.LocalScalar row ->
                  let part = "Emission.Memory.Operations.LocalScalar"
                  if not (revision.Nodes.TryFind row.Site |> Option.exists (fun node ->
                      match node.Kind,node.Children with SemanticKind.Binding(_,true,_,_),[initial] -> initial=row.Initializer | _ -> false)) then
                      yield defect (part + ".Initializer") row.Site "The local scalar does not name its actual cell initializer."
                  yield! body (part + ".Initializer") row.Initializer
                  yield! residence (part + ".Residence") row.Residence
                  if (match row.Residence with MemoryResidence.Stack _ -> false | _ -> true) then
                      yield defect (part + ".Residence") row.Site "A local scalar requires its source stack activation."
                  if row.Bytes <= 0 || row.Alignment <= 0 then
                      yield defect (part + ".Layout") row.Site "A local scalar requires a positive extent and alignment."
                  if revision.CurrentClaims.TryFind row.Layout |> Option.map _.Body <>
                     Some(ObligationBody.ContinuationLayout([0,row.Bytes,row.Alignment],row.Bytes,row.Alignment)) then
                      yield defect (part + ".Layout") row.Site "The layout claim differs from the local scalar."
                  if not (revision.CurrentClaims.TryFind row.Capacity |> Option.exists (fun claim ->
                      match claim.Body with ObligationBody.CapacityFits(bytes,capacity) -> bytes=int64 row.Bytes && bytes<=capacity | _ -> false)) then
                      yield defect (part + ".Capacity") row.Site "The local scalar lacks its current capacity claim."
                  if revision.Emission.Numeric.Values.TryFind row.Site |> Option.map _.Slot <> Some row.Element then
                      yield defect (part + ".Element") row.Site "The local scalar differs from its source carrier."
                  for read in row.Reads do
                      yield! body (part + ".Read") read
                      if not (revision.Nodes.TryFind read |> Option.exists (fun node -> match node.Kind with SemanticKind.VarRef(_,Some binding) -> binding=row.Site | _ -> false)) then
                          yield defect (part + ".Read") read "The scalar read names another binding."
                  for site,value in row.Writes do
                      yield! body (part + ".Write") site
                      yield! body (part + ".Value") value
                      if not (revision.Nodes.TryFind site |> Option.exists (fun node -> match node.Kind with SemanticKind.Set(target,actual) -> row.Reads.Contains target && actual=value | _ -> false)) then
                          yield defect (part + ".Write") site "The scalar write differs from its binding or value."
              | MemoryWitnessOperation.ArrayLiteral row ->
                  if (match row.Residence with MemoryResidence.Heap _ -> true | _ -> false) then
                      yield defect "Emission.Memory.Operations.ArrayLiteral.Residence" row.Site "Heap residence requires the exact checked-result snapshot account, not an array literal."
                  for element, adaptation in row.Elements do
                      yield! body "Emission.Memory.Operations.ArrayLiteral.Elements" element
                      for adaptation in Option.toList adaptation do
                          yield! adaptationRow "Emission.Memory.Operations.ArrayLiteral.Adaptation" row.Site element adaptation
                  yield! residence "Emission.Memory.Operations.ArrayLiteral.Residence" row.Residence
              | MemoryWitnessOperation.ArrayAllocation row ->
                  match row.Residence with
                  | MemoryResidence.Heap(application,space) ->
                      let held = memory.Operations.Values |> Seq.exists (function
                          | MemoryWitnessOperation.Utf8Validation validation when validation.Storage=MemoryCheckedSnapshotStorage.Allocated row ->
                              validation.Construction.Returned |> Option.exists (fun returned -> returned.Application=application && returned.Space=space)
                          | _ -> false)
                      if not held then
                          yield missingRow "Emission.Memory.Operations.ArrayAllocation.Residence" "exact checked-result heap snapshot account" row.Site
                  | _ -> ()
                  yield! body "Emission.Memory.Operations.ArrayAllocation.Count" row.Count
                  yield! scalarRow revision "Emission.Memory.Operations.ArrayAllocation.CountCarrier" row.Count row.CountCarrier
                  yield! requirement "Emission.Memory.Operations.ArrayAllocation.Requirement" row.Requirement
                  yield! residence "Emission.Memory.Operations.ArrayAllocation.Residence" row.Residence
                  let construction = row.Construction
                  let part = "Emission.Memory.Operations.ArrayAllocation.Construction"
                  if construction.Site <> row.Site || construction.Count.Reference <> row.Count ||
                     construction.Guard.Count <> row.Count ||
                     construction.Guard.Requirement <> row.Requirement.Site ||
                     construction.Guard.Predicate <> row.Requirement.Condition ||
                     construction.Guard.Frontier <> row.Requirement.Frontier ||
                     construction.Guard.Continuation <> row.Requirement.Continuation then
                      yield defect part row.Site "The allocation differs from its source count and requirement construction."
                  match construction.Default, construction.Initialization with
                  | Some value, initialization ->
                      let zero =
                          match revision.Nodes.TryFind value, row.Element with
                          | Some { Kind = SemanticKind.Literal(NativeLiteral.Bool false) }, SettledSlot.Bool
                          | Some { Kind = SemanticKind.Literal(NativeLiteral.Char '\000') }, SettledSlot.Char
                          | Some { Kind = SemanticKind.Literal(NativeLiteral.Int(0L, _)) }, SettledSlot.Integer _
                          | Some { Kind = SemanticKind.Literal(NativeLiteral.UInt(0UL, _)) }, SettledSlot.Integer _ -> true
                          | _ -> false
                      if not zero then
                          yield defect part row.Site "The source allocation default is not the exact zero value of its selected element."
                      match initialization with
                      | Some init ->
                          let writes =
                              memory.Operations.Values |> Seq.choose (function
                                  | MemoryWitnessOperation.ArrayAccess access when access.Bounds.Requirement.Frontier = init.Write -> Some access
                                  | _ -> None) |> Seq.toList
                          match writes with
                          | [write] when write.Bounds.Requirement.Continuation = write.Site &&
                                         write.Buffer = init.Buffer && write.Index = init.Current &&
                                         write.Value = Some value && write.Element = row.Element -> ()
                          | _ -> yield defect part row.Site "The initialization construction differs from its exact guarded zero write."
                      | None when row.MinimumCount = 0I && row.MaximumCount = 0I -> ()
                      | None -> yield defect part row.Site "A nonempty zero allocation has no retained initialization construction."
                  | None, None ->
                      let delivered,reason=asyncDelivery row
                      if not delivered && not (memory.ArrayCopies.Values |> Seq.exists (fun copy ->
                          copy.Allocation = Some row.Site && copy.Site = construction.Owner && copy.CountOperand = construction.Count)) then
                          yield defect part row.Site ("An uninitialized allocation has no exact source copy or complete async delivery construction. " + reason)
                  | None, Some _ -> yield defect part row.Site "An initialization construction has no source default value."
              | MemoryWitnessOperation.Address row ->
                  match row.Place with
                  | MemoryPlace.MutableCell binding -> yield! body "Emission.Memory.Operations.Address.Binding" binding
                  | MemoryPlace.ExistingReference source -> yield! body "Emission.Memory.Operations.Address.Source" source
                  | MemoryPlace.RecordField(receiver, _, _) -> yield! body "Emission.Memory.Operations.Address.Receiver" receiver
                  | MemoryPlace.ArrayElement(buffer, index, account) ->
                      if account.Buffer <> buffer || account.Index <> index then
                          yield defect "Emission.Memory.Operations.Address.Bounds" row.Site "The address bounds identify different array operands."
                      yield! bounds "Emission.Memory.Operations.Address.Bounds" account
              | MemoryWitnessOperation.StringView row ->
                  yield! body "Emission.Memory.Operations.StringView.Source" row.Source
                  yield! representation "Emission.Memory.Operations.StringView.SourceCarrier" row.Source row.SourceCarrier
                  yield! representation "Emission.Memory.Operations.StringView.ResultCarrier" row.Site row.ResultCarrier
                  yield! scalarRow revision "Emission.Memory.Operations.StringView.Extent" row.Extent.Site row.Extent
                  for construction in Option.toList row.Checked do
                      yield! checkedString "Emission.Memory.Operations.StringView.Checked" construction
                      if construction.Text<>row.Site || construction.Owner<>row.Owner || construction.Snapshot<>row.Snapshot || row.Direction<>MemoryStringViewDirection.FromBytes then
                          yield defect "Emission.Memory.Operations.StringView.Checked" row.Site "The validated success view identifies a different checked snapshot or native outcome."
                  match memory.ArrayCopies.TryFind row.Snapshot with
                  | Some copy when copy.Site = row.Snapshot && copy.CountCarrier = row.Extent ->
                      match row.Direction with
                      | MemoryStringViewDirection.FromBytes when row.Source <> row.Snapshot ->
                          yield defect "Emission.Memory.Operations.StringView.Snapshot" row.Site "The constructed string source differs from its snapshot."
                      | MemoryStringViewDirection.ToBytes when copy.Source <> row.Site ->
                          yield defect "Emission.Memory.Operations.StringView.Snapshot" row.Site "The snapshot copy reads a different internal string view."
                      | _ -> ()
                  | _ -> yield missingRow "Emission.Memory.Operations.StringView.Snapshot" "Emission.Memory.ArrayCopies with the exact snapshot and count carrier" row.Snapshot
              | MemoryWitnessOperation.Utf8Validation row ->
                  let part="Emission.Memory.Operations.Utf8Validation"
                  yield! checkedString part row.Construction
                  yield! representation (part+".SourceCarrier") row.Construction.Snapshot row.SourceCarrier
                  if row.Site<>row.Construction.Validation || memory.ArrayCopies.TryFind row.Construction.Snapshot<>Some row.Copy ||
                     row.Copy.Allocation<>Some(storageSite row.Storage) || not(storageCurrent row.Construction row.Storage) then
                      yield defect part row.Site "The UTF-8 scan lost its exact private copy and source-authorized snapshot storage."
                  if row.Copy.Source<>row.Construction.Input || row.Copy.Count<>row.Construction.Length then
                      yield defect part row.Site "The UTF-8 copy source/count differs from its exact construction input/length."
              | MemoryWitnessOperation.ConstructedValue row ->
                  let part="Emission.Memory.Operations.ConstructedValue"
                  yield! body (part+".Owner") row.Owner
                  yield! residence part row.Residence
                  for useId in row.Uses do yield! body (part+".Uses") useId
                  if not(row.Uses.Contains row.Site) || row.Owner<>row.Construction.Owner ||
                     (row.Site<>row.Construction.Success && row.Site<>row.Construction.Failure) ||
                     revision.Emission.Numeric.SourceTypes.TryFind row.Site<>Some row.SourceType then
                      yield defect part row.Site "The constructed instance lost its exact source type, owner or complete held use support."
                  yield! checkedString part row.Construction
                  let claim id expected support =
                      match revision.CurrentClaims.TryFind id,revision.ObligationSources.TryFind id with
                      | Some info,Some rows when info.Body=expected &&
                          (support |> List.forall(fun source -> rows |> List.exists(List.contains source))) -> true
                      | _ -> false
                  match revision.Emission.Numeric.Layouts.TryFind row.SourceType,row.Residence with
                  | Some(SettledLayout.Union(_,_,Some bytes,Some alignment)),
                    (MemoryResidence.Stack(scope,space) | MemoryResidence.Heap(scope,space)) when bytes>0 && alignment>0 ->
                      match row.Residence,revision.Nodes.TryFind scope with
                      | MemoryResidence.Stack _,Some {Kind=SemanticKind.Lambda _} -> ()
                      | MemoryResidence.Heap _,Some {Kind=SemanticKind.Application _} when checkedResidence row.Construction row.Residence -> ()
                      | _ -> yield defect part row.Site "The constructed instance lacks its exact source activation or checked return instance."
                      let support=[row.Site;row.Platform;scope;space]
                      if not(claim row.Layout (ObligationBody.ContinuationLayout([0,bytes,alignment],bytes,alignment)) support) then
                          yield defect part row.Site "The constructed instance lost its exact current layout proof supported by this site."
                      let capacityClaims site residence proofs =
                          match residence with
                          | MemoryResidence.Stack(activation,declaredSpace)
                          | MemoryResidence.Heap(activation,declaredSpace) when declaredSpace=space ->
                              revision.CurrentClaims |> Map.toList |> List.choose(fun (id,info) ->
                                  match info.Body,revision.ObligationSources.TryFind id with
                                  | ObligationBody.CapacityFits(_,capacity),Some rows when proofs |> Set.contains id ->
                                      if [site;activation;declaredSpace] |> List.forall(fun source -> rows |> List.exists(List.contains source)) then Some capacity else None
                                  | _ -> None)
                          | _ -> []
                      // Reuse the exact snapshot's authored allocation claim;
                      // the omitted platform AST remains source-owned.
                      let snapshotCapacities=
                          match memory.Operations.TryFind row.Construction.Validation with
                          | Some(MemoryWitnessOperation.Utf8Validation validation) when validation.Construction=row.Construction ->
                              match validation.Storage with
                              | MemoryCheckedSnapshotStorage.Allocated allocation when allocation.Residence=row.Residence ->
                                  capacityClaims allocation.Site allocation.Residence allocation.Participants |> List.distinct
                              | MemoryCheckedSnapshotStorage.Empty empty when storageCurrent row.Construction validation.Storage ->
                                  capacityClaims row.Site row.Residence (Set.singleton row.Capacity) |> List.distinct
                              | _ -> []
                          | _ -> []
                      let sameSpaceCapacities=
                          memory.Operations.Values |> Seq.collect(function
                              | MemoryWitnessOperation.ArrayAllocation allocation -> capacityClaims allocation.Site allocation.Residence allocation.Participants
                              | MemoryWitnessOperation.ArrayLiteral allocation -> capacityClaims allocation.Site allocation.Residence allocation.Participants
                              | MemoryWitnessOperation.ConstructedValue value -> capacityClaims value.Site value.Residence (Set.singleton value.Capacity)
                              | _ -> []) |> Set.ofSeq
                      match snapshotCapacities with
                      | [capacity] ->
                          if not(claim row.Capacity (ObligationBody.CapacityFits(int64 bytes,capacity)) support) then
                              yield defect part row.Site "The constructed instance lost its exact declared-space capacity proof supported by this site."
                          if sameSpaceCapacities<>Set.singleton capacity then
                              yield defect part row.Site "The same-space source allocation capacity claims disagree."
                      | _ -> yield defect part row.Site "The constructed instance lacks its exact same-residence snapshot capacity claim."
                  | _ -> yield defect part row.Site "The constructed instance lacks its exact settled union layout and source residence."
                  match revision.Nodes.TryFind row.Site with
                  | Some {Kind=SemanticKind.DUConstruct _} -> ()
                  | _ -> yield defect part row.Site "The constructed-value storage site is not its exact native construction."
              | MemoryWitnessOperation.SnapshotRetirement row ->
                  let part="Emission.Memory.Operations.SnapshotRetirement"
                  yield! checkedString part row.Construction
                  match row.Storage with
                  | MemoryCheckedSnapshotStorage.Allocated allocation -> yield! residence part allocation.Residence
                  | MemoryCheckedSnapshotStorage.Empty empty -> yield! emptySnapshot part empty
                  if row.Site<>row.Construction.Retirement ||
                     not(storageCurrent row.Construction row.Storage) then
                      yield defect part row.Site "The unsuccessful snapshot discard lacks its exact source storage and retirement authority."
              | MemoryWitnessOperation.EmptySnapshot row ->
                  yield! emptySnapshot "Emission.Memory.Operations.EmptySnapshot" row
              | MemoryWitnessOperation.CheckedResultRetirement row ->
                  let part="Emission.Memory.Operations.CheckedResultRetirement"
                  yield! body (part+".Value") row.Value
                  yield! checkedString part row.Construction
                  match row.Construction.Returned with
                  | Some returned ->
                      let expected =
                          match row.Target with
                          | MemoryCheckedRetirementTarget.Backing
                          | MemoryCheckedRetirementTarget.EmptyBacking ->
                              row.Site=returned.SomeBackingRetirement &&
                              (match memory.Operations.TryFind row.Construction.Validation,row.Target with
                               | Some(MemoryWitnessOperation.Utf8Validation {Storage=MemoryCheckedSnapshotStorage.Empty _}),MemoryCheckedRetirementTarget.EmptyBacking -> true
                               | Some(MemoryWitnessOperation.Utf8Validation {Storage=MemoryCheckedSnapshotStorage.Allocated _}),MemoryCheckedRetirementTarget.Backing -> true
                               | _ -> false) &&
                              (match revision.Nodes.TryFind returned.SomeUse with
                               | Some {Kind=SemanticKind.Application(_, [payload])} -> payload=row.Value
                               | _ -> false)
                          | MemoryCheckedRetirementTarget.Carrier ->
                              (row.Site=returned.SomeCarrierRetirement || row.Site=returned.NoneCarrierRetirement) && row.Value=returned.Actual
                      if not expected then
                          yield defect part row.Site "The cleanup changed its exact caller payload/carrier role or occurrence."
                  | None -> yield defect part row.Site "Caller cleanup lacks a source-authored checked-result lifetime."
          for KeyValue(key, row) in memory.ArrayCopies do
              if key <> row.Site then yield defect "Emission.Memory.ArrayCopies.Site" key "An array copy is filed under a different site."
              for id in [row.Site; row.Source; row.SourceOffset; row.Destination; row.DestinationOffset; row.Count] @ Option.toList row.Loop do
                  yield! body "Emission.Memory.ArrayCopies.Operand" id
              yield! scalarRow revision "Emission.Memory.ArrayCopies.CountCarrier" row.Count row.CountCarrier
              for allocation in Option.toList row.Allocation do
                  match memory.Operations.TryFind allocation with
                  | Some(MemoryWitnessOperation.ArrayAllocation row) when row.Site = allocation -> ()
                  | Some(MemoryWitnessOperation.EmptySnapshot empty) when empty.Site=allocation && empty.Snapshot=row.Site -> ()
                  | _ -> yield missingRow "Emission.Memory.ArrayCopies.Allocation" "Emission.Memory.Operations (array allocation)" allocation
              for row in Option.toList row.Read do yield! copyAccess "Emission.Memory.ArrayCopies.Read" row
              for row in Option.toList row.Write do yield! copyAccess "Emission.Memory.ArrayCopies.Write" row
              for row in row.Requirements do yield! requirement "Emission.Memory.ArrayCopies.Requirements" row ]

    /// A source storage reservation and its selected entries name the same
    /// immutable space and ordered objects. No source declaration body or
    /// capacity calculation is needed to compare these stored accounts.
    let private programStorageRows (revision: Revision) =
        let check part (storage: ProgramStorageInventory) =
            let identityName =
                function
                | ProgramStorageIdentity.Allocation id -> sprintf "allocation:%d" (NodeId.value id)
                | ProgramStorageIdentity.BindingSlot id -> sprintf "binding:%d" (NodeId.value id)

            [
                for KeyValue(identity, entry) in storage.Entries do
                    let id =
                        match identity with
                        | ProgramStorageIdentity.Allocation id
                        | ProgramStorageIdentity.BindingSlot id -> id

                    if identity <> entry.Identity then
                        yield defect (part + ".Entries.Identity") id "A storage entry is filed under a different identity."

                    match storage.Reservations.TryFind entry.SpaceNode with
                    | Some reservation when reservation.Space = entry.Space -> ()
                    | _ -> yield missingRow (part + ".Entries.SpaceNode") "Reservations with the exact declared space" entry.SpaceNode

                    match entry.Shape with
                    | ProgramStorageShape.NativeEntry formation ->
                        let source = revision.Nodes.TryFind id

                        let initializer =
                            revision.Emission.Storage.Startup
                            |> Option.bind (fun startup ->
                                if not (startup.ValueBindings.Contains id) then
                                    None
                                else
                                    startup.Initializers |> List.tryFind (fun row -> row.Binding = id))

                        let correspondence =
                            match identity, source, initializer, revision.Emission.Boundary.Entries.TryFind formation with
                            | ProgramStorageIdentity.BindingSlot binding,
                              Some {
                                       Kind = SemanticKind.Binding(_, false, false, None)
                                       Children = [ actual ]
                                       Type = ty
                                   },
                              Some startup,
                              Some native ->
                                binding = id
                                && actual = startup.Initializer
                                && ty = entry.SourceType
                                && ty = native.SourceType
                                && native.Formation = formation
                                && native.Transport.Contains binding
                                && native.Transport.Contains actual
                                && Set.isSubset
                                    (Set.ofList [ binding; actual; formation; native.Operand; native.Declaration ])
                                    entry.Participants
                                && (revision.Emission.Boundary.Loading
                                    |> Option.exists (fun loading -> loading.Identity = native.Loading))
                                && revision.Emission.Boundary.Imports.ContainsKey native.Import
                            | _ -> false

                        if not correspondence then
                            yield
                                defect
                                    (part + ".Entries.NativeEntry")
                                    id
                                    "The native entry slot lacks its exact immutable startup initializer and current imported-entry loading correspondence."

                        let layout =
                            match revision.Platform.Pointer with
                            | Ok bits when bits > 0 && bits % 8 = 0 ->
                                entry.Bytes = bits / 8
                                && entry.Alignment > 0
                                && (entry.Alignment &&& (entry.Alignment - 1)) = 0
                            | _ -> false

                        if not layout then
                            yield
                                defect
                                    (part + ".Entries.NativeEntry.Layout")
                                    id
                                    "The native entry slot differs from its declared positive Pointer extent and power-of-two alignment."

                        for KeyValue(read, node) in revision.Nodes do
                            match node.Kind with
                            | SemanticKind.VarRef(_, Some binding) when binding = id ->
                                match
                                    revision.SourceReadings.BindingUses.TryFind read, revision.Emission.Boundary.Entries.TryFind formation
                                with
                                | Some bindingUse, Some native when
                                    bindingUse.Binding = id
                                    && bindingUse.Class = SourceBindingClass.ImmutableValue
                                    && bindingUse.IsProgramSlotIntent
                                    && bindingUse.HasProgramSlotAuthority
                                    && native.Transport.Contains read
                                    ->
                                    ()
                                | _ ->
                                    yield
                                        defect
                                            (part + ".Entries.NativeEntry.Read")
                                            read
                                            "The native entry slot read lacks its exact immutable binding, storage and entry transport account."
                            | _ -> ()
                    | ProgramStorageShape.CallableCell environmentBytes ->
                        // The cell is the residence of a published mutable callable protocol,
                        // never a protocol of its own: binding, source type and retained
                        // environment come from that one storage row, and the binding's
                        // published lifetime is program-long.
                        let storageRows =
                            revision.Codata.MutableCallableStorage
                            |> Map.toList
                            |> List.filter (fun (_, row) -> row.Binding = id)

                        let correspondence =
                            match identity, storageRows with
                            | ProgramStorageIdentity.BindingSlot binding, [ _, row ] ->
                                binding = id
                                && row.SourceType = entry.SourceType
                                && row.EnvironmentBytes = environmentBytes
                                && entry.Participants.Contains binding
                                && revision.Codata.Escapes.TryFind binding = Some EscapeKind.StaticLifetime
                            | _ -> false

                        if not correspondence then
                            yield
                                defect
                                    (part + ".Entries.CallableCell")
                                    id
                                    "The callable cell lacks exactly one published Codata.MutableCallableStorage row for its binding with the same source type and environment bytes, or a program-long lifetime."

                        if storage.Entries.ContainsKey(ProgramStorageIdentity.Allocation id) then
                            yield
                                defect
                                    (part + ".Entries.CallableCell.Identity")
                                    id
                                    "A callable cell binding is also filed as a program allocation."

                        let layout =
                            match revision.Platform.Pointer, environmentBytes with
                            | Ok bits, environment when
                                bits > 0
                                && bits % 8 = 0
                                && (environment |> Option.forall (fun bytes -> bytes > 0))
                                ->
                                entry.Bytes = bits / 8 + defaultArg environment 0
                                && entry.Alignment = bits / 8
                            | _ -> false

                        if not layout then
                            yield
                                defect
                                    (part + ".Entries.CallableCell.Layout")
                                    id
                                    "The callable cell differs from one Pointer-extent discriminator followed by its positive environment bytes at Pointer alignment."
                    | _ -> ()
                for KeyValue(space, reservation) in storage.Reservations do
                    let entries =
                        storage.Entries
                        |> Map.toList
                        |> List.filter (fun (_, entry) -> entry.SpaceNode = space)

                    let expected: BAREWire.Platform.StorageRequest list =
                        entries
                        |> List.map (fun (identity, entry) ->
                            {
                                Name = identityName identity
                                Length = int64 entry.Bytes
                                Alignment = entry.Alignment
                            })

                    if entries.IsEmpty || Array.toList reservation.Requests <> expected then
                        yield
                            defect (part + ".Reservations") space "The ordered reserved objects differ from the storage entries for this space."
            ]

        check "Codata.ProgramStorage" revision.Codata.ProgramStorage
        @ check "Emission.Storage.ProgramStorage" revision.Emission.Storage.ProgramStorage
        @ (if revision.Codata.ProgramStorage = revision.Emission.Storage.ProgramStorage then
               []
           else
               [
                   {
                       Part = "Emission.Storage.ProgramStorage"
                       Node = None
                       Reason = "The program storage account differs from Codata.ProgramStorage."
                   }
               ])

    /// A kernel's ordered scalar steps repeat the numeric owner's settled rows.
    /// Topology declarations, copied ingress premises and metadata omissions are
    /// separate source accounts; none can authorize an executable step.
    let private spatialRows (revision: Revision) =
        let spatial = revision.Emission.Spatial
        let need part table id present = if present then [] else [missingRow part table id]
        let body part id = need part "Nodes (executable occurrence)" id (revision.Nodes.ContainsKey id)
        let context part id = need part "live body or SourceReadings.ContextHeaders" id
                                 (revision.Nodes.ContainsKey id || revision.SourceReadings.ContextHeaders.ContainsKey id)
        let obligations part ids =
            ids |> List.collect (fun id -> need part "CurrentClaims" id (revision.CurrentClaims.ContainsKey id))
        [ for KeyValue(key, kernel) in spatial.Kernels do
              let part = "Emission.Spatial.Kernels"
              if key <> kernel.Site then yield defect (part + ".Site") key "A kernel is filed under a different site."
              yield! context (part + ".Scope") kernel.Scope
              yield! obligations (part + ".Obligations") kernel.Obligations
              let ingress = kernel.Ingress
              if ingress.Site <> kernel.Site || ingress.Scope <> kernel.Scope || ingress.ComputeBinding <> kernel.ComputeBinding ||
                 ingress.Implementation <> kernel.Implementation || ingress.Parameters <> kernel.Parameters || ingress.Result <> kernel.Result then
                  yield defect (part + ".Ingress") kernel.Site "The ingress signature differs from its kernel account."
              if kernel.Target.Declaration <> ingress.Target then
                  yield defect (part + ".Target") kernel.Site "The selected target declaration differs from its ingress account."
              for id in [ingress.Target; ingress.Core] do
                  yield! need (part + ".Ingress.Declaration") "the ingress's Premises" id (ingress.Premises.ContainsKey id)
              for transport in ingress.Inputs @ [ingress.Output] do
                  yield! need (part + ".Ingress.Transport") "the ingress's Premises" transport.Declaration (ingress.Premises.ContainsKey transport.Declaration)
              for id in ingress.ComputePath do
                  yield! need (part + ".Ingress.ComputePath") "live code or the ingress's Uses" id
                      (revision.Nodes.ContainsKey id || ingress.Uses.ContainsKey id)
              for KeyValue(id, fact) in ingress.Uses do
                  if System.String.IsNullOrWhiteSpace fact.Form then yield defect (part + ".Ingress.Uses") id "A copied declaration fact has no form."
              for KeyValue(id, fact) in ingress.Premises do
                  if System.String.IsNullOrWhiteSpace fact.Form then yield defect (part + ".Ingress.Premises") id "A copied premise fact has no form."
              for step in kernel.Steps do
                  let stepPart = part + ".Steps"
                  match step with
                  | KernelScalarStep.Parameter(site, ordinal, carrier) ->
                      yield! body (stepPart + ".Site") site
                      if kernel.Parameters |> List.tryItem ordinal |> Option.map snd <> Some site then
                          yield defect stepPart site "A scalar parameter differs from the kernel's ordered formal account."
                      yield! scalarRow revision (stepPart + ".Carrier") site carrier
                  | KernelScalarStep.Literal(site, _, carrier) ->
                      yield! body (stepPart + ".Site") site
                      yield! scalarRow revision (stepPart + ".Carrier") site carrier
                  | KernelScalarStep.Alias(site, source, carrier, adaptation) ->
                      yield! body (stepPart + ".Site") site
                      yield! body (stepPart + ".Source") source
                      yield! scalarRow revision (stepPart + ".Carrier") site carrier
                      for row in Option.toList adaptation do yield! adaptationRow (stepPart + ".Adaptation") site source row
                  | KernelScalarStep.Operation operation ->
                      if revision.Emission.Numeric.Operations.TryFind operation.Site <> Some operation then
                          yield missingRow (stepPart + ".Operation") "Emission.Numeric.Operations with the exact scalar operation" operation.Site
                      yield! numericOperationRow revision (stepPart + ".Operation") operation
          for KeyValue(key, hardware) in spatial.Hardware do
              let part = "Emission.Spatial.Hardware"
              if key <> hardware.Site then yield defect (part + ".Site") key "A hardware module is filed under a different site."
              yield! context (part + ".Scope") hardware.Scope
              yield! obligations (part + ".Obligations") hardware.Obligations
              // Clock identities are source declaration provenance. This exact
              // path account does not grant executable or general table roles.
              for field, id in ["ClockReference", hardware.ClockReference; "ClockDeclaration", hardware.ClockDeclaration] do
                  yield! need (part + "." + field) "the hardware module's ClockPath" id (hardware.ClockPath.Contains id) ]

    /// Startup ordering names a module context and live initialization actions.
    /// The module header does not stand in for either executable identity.
    let private startupRows (revision: Revision) =
        [ for startup in Option.toList revision.Emission.Storage.Startup do
              for row in startup.Initializers do
                  match revision.SourceReadings.ContextHeaders.TryFind row.Module with
                  | Some header when header.Identity = row.Module && header.Ports.ContainsKey OccurrencePort.ModuleDeclaration -> ()
                  | _ -> yield missingRow "Emission.Storage.Startup.Initializers.Module" "SourceReadings.ContextHeaders (module declaration account)" row.Module
                  for id in [row.Binding; row.Initializer] do
                      if not (revision.Nodes.ContainsKey id) then yield missingBody "Emission.Storage.Startup.Initializers.Action" id ]

    /// Agreement of stored foreign hypotheses, invocation incidence and current
    /// ledger citizens. This performs no inference or conditional discharge.
    let private foreignHypothesisFact (revision: Revision) (hypothesis: ForeignResultHypothesis) id =
        hypothesis.Quote = id
        && List.contains hypothesis revision.Emission.Boundary.ResultHypotheses

    let private foreignApplicationFact (revision: Revision) (application: ForeignResultApplication) id =
        let boundary = revision.Emission.Boundary

        revision.Nodes.ContainsKey id
        || (application.Declaration = id
            && (boundary.Imports
                |> Map.exists (fun _ imported ->
                    imported.DeclarationFacts.ContainsKey id || imported.SourceTypes.ContainsKey id)))
        || (List.contains id application.Context
            && revision.SourceReadings.ContextHeaders.ContainsKey id)
        || (application.Hypothesis
            |> Option.exists (fun hypothesis -> foreignHypothesisFact revision hypothesis id))

    let private foreignAbiFact (revision: Revision) (model: ForeignResultCoverageModel) id =
        revision.Emission.Boundary.Calls.TryFind model.Application.Call
        |> Option.exists (fun call ->
            revision.Emission.Boundary.Imports.TryFind call.Import
            |> Option.exists (fun imported ->
                imported.Binding = model.Application.Declaration
                && imported.DeclarationFacts.ContainsKey id))

    let private foreignDestinationFact (revision: Revision) (model: ForeignResultCoverageModel) id =
        revision.Emission.Numeric.Values.TryFind model.Application.Call
        |> Option.exists (fun carrier -> carrier.Declaration = Some id)

    let private foreignClaimFact revision (model: ForeignResultCoverageModel) id =
        foreignApplicationFact revision model.Application id
        || (model.Abi = Some id && foreignAbiFact revision model id)
        || (model.DestinationDeclaration = Some id
            && foreignDestinationFact revision model id)

    let private foreignResultRows (revision: Revision) =
        let hypotheses = revision.Emission.Boundary.ResultHypotheses
        let uses = revision.Emission.Numeric.ForeignResultUses
        let fail site suffix reason = defect ("Emission.Numeric.ForeignResultUses." + suffix) site reason
        let roles = [ForeignResultProofRole.LogicalCoverage; ForeignResultProofRole.AbiNarrowing]
        let ordinal role = if role = ForeignResultProofRole.LogicalCoverage then 0 else 1
        let participant call role index node : Participant = {Node = node; Role = role; Ordinal = index; Group = call}
        [ for hypothesis in hypotheses do
              if System.String.IsNullOrWhiteSpace hypothesis.Identity || System.String.IsNullOrWhiteSpace hypothesis.Version ||
                 System.String.IsNullOrWhiteSpace hypothesis.Source then
                  yield defect "Emission.Boundary.ResultHypotheses.Provenance" hypothesis.Declaration "An external execution hypothesis has incomplete identity, version or source."
              if hypotheses |> List.filter (fun row -> row.Declaration = hypothesis.Declaration) |> List.length <> 1 then
                  yield defect "Emission.Boundary.ResultHypotheses.Declaration" hypothesis.Declaration "A declaration has duplicate external result hypotheses."
              for bound in [hypothesis.Lower; hypothesis.Upper] do
                  match bound with
                  | ForeignResultBound.Argument index when index < 0 ->
                      yield defect "Emission.Boundary.ResultHypotheses.Argument" hypothesis.Declaration "A result bound has a negative argument ordinal."
                  | _ -> ()
          for account in uses do
              let application = account.Application
              let call = application.Call
              if uses |> List.filter (fun row -> row.Application.Call = call && row.Application.Context = application.Context) |> List.length <> 1 then
                  yield fail call "Application" "The exact call/context account is duplicated."
              match application.Hypothesis, hypotheses |> List.filter (fun row -> row.Declaration = application.Declaration) with
              | None, [] -> ()
              | Some hypothesis, [current] when hypothesis = current && hypothesis.Declaration = application.Declaration -> ()
              | _ -> yield fail call "Hypothesis" "The invocation hypothesis or its absence differs from the exact current declaration census."
              if (application.Arguments |> List.map _.Index) <> [0 .. application.Arguments.Length - 1] then
                  yield fail call "Arguments" "The actual arguments lack exact consecutive source ordinals."
              for hypothesis in Option.toList application.Hypothesis do
                  for bound in [hypothesis.Lower; hypothesis.Upper] do
                      match bound with
                      | ForeignResultBound.Argument index when index < 0 || index >= application.Arguments.Length ->
                          yield fail call "Arguments" "A result endpoint names an absent actual argument."
                      | _ -> ()
              // Replay the numeric owner's complete ABI ingress embedding,
              // separately from conditional behavior/refinement models.
              let ingress =
                  match application.Hypothesis, account.Claims, revision.Emission.Boundary.Calls.TryFind call,
                        revision.Emission.Numeric.Values.TryFind call with
                  | None, [ForeignResultProofRole.AbiNarrowing,citizen], Some actual, Some carrier ->
                      match revision.Emission.Boundary.Imports.TryFind actual.Import, revision.CurrentClaims.TryFind citizen with
                      | Some imported, Some claim when imported.Binding=application.Declaration ->
                          let abiRange =
                              match imported.Result with
                              | Some(BoundaryScalar.Integer(bits,signed)) when bits>0 ->
                                  Some(if signed then ValueRange.Bounded(-(1I <<< (bits-1)), (1I <<< (bits-1))-1I)
                                       else ValueRange.Bounded(0I,(1I <<< bits)-1I))
                              | _ -> None
                          match abiRange, claim.Body with
                          | Some(ValueRange.Bounded(lo,hi) as abi), ObligationBody.IntegerRepresentationCoverage(a,b,minimum,maximum)
                              when carrier.Range=abi && a=lo && b=hi && minimum<=lo && hi<=maximum ->
                              let capacity =
                                  carrier.Obligations |> List.choose(fun proof ->
                                      revision.CurrentClaims.TryFind proof |> Option.bind(fun held ->
                                          match held.Body with
                                          | ObligationBody.IntegerRepresentationCoverage(a,b,minimum,maximum) when a=lo && b=hi -> Some(minimum,maximum)
                                          | _ -> None))
                                  |> function [capacity] -> Some capacity | _ -> None
                              if capacity=Some(minimum,maximum) then Some(imported.Identity,carrier.Declaration) else None
                          | _ -> None
                      | _ -> None
                  | _ -> None
              let expectedRoles = if ingress.IsSome then [ForeignResultProofRole.AbiNarrowing] else roles
              if List.map fst account.Claims <> expectedRoles || (account.Claims |> List.map snd |> List.distinct).Length <> expectedRoles.Length then
                  yield fail call "Claims" "Logical coverage and ABI narrowing must retain two distinct ordered claim citizens."
              let expected =
                  [participant call ParticipantRole.ForeignResultDeclaration 0 application.Declaration
                   participant call ParticipantRole.ForeignResultCall 0 call] @
                  (application.Context |> List.mapi (participant call ParticipantRole.ForeignResultContext)) @
                  (application.Hypothesis |> Option.map (fun hypothesis -> participant call ParticipantRole.ForeignResultHypothesis 0 hypothesis.Quote) |> Option.toList) @
                  (application.Arguments |> List.map (fun argument -> participant call ParticipantRole.ForeignResultActual argument.Index argument.Node))
              let models =
                  account.Claims |> List.choose (fun (role, citizen) ->
                      match revision.CurrentClaims.TryFind citizen with
                      | Some claim ->
                          match claim.Body with
                          | ObligationBody.ForeignResultCoverage model when model.Application = application && model.Role = role -> Some(role, citizen, model)
                          | _ -> None
                      | None -> None)
              if models.Length + (if ingress.IsSome then 1 else 0) <> account.Claims.Length then
                  yield fail call "Claims" "A claim citizen lacks its exact current conditional model, role or invocation."
              for _, _, model in models do
                  for abi in Option.toList model.Abi do
                      if not (foreignAbiFact revision model abi) then
                          yield
                              fail
                                  abi
                                  "Abi"
                                  "A conditional ABI premise lacks its own call's imported declaration fact."

                  for destination in Option.toList model.DestinationDeclaration do
                      if not (foreignDestinationFact revision model destination) then
                          yield
                              fail
                                  destination
                                  "Destination"
                                  "A conditional destination premise differs from its own call's selected numeric carrier."

                  for identity, carrier in
                      [
                          model.AbiIdentity, model.Abi
                          model.DestinationIdentity, model.DestinationDeclaration
                      ] do
                      match identity with
                      | Some value when System.String.IsNullOrWhiteSpace value || carrier.IsNone ->
                          yield
                              fail
                                  call
                                  "Provenance"
                                  "A stated foreign-result premise anchor is blank or lacks its current premise node."
                      | _ -> ()

              let conditional = models |> List.collect (fun (role, _, model) ->
                  (model.Abi |> Option.map (participant call ParticipantRole.ForeignResultAbi (ordinal role)) |> Option.toList) @
                  (model.DestinationDeclaration |> Option.map (participant call ParticipantRole.ForeignResultDestination (ordinal role)) |> Option.toList))
              let ingressParticipants =
                  ingress |> Option.map(fun (abi,destination) ->
                      participant call ParticipantRole.ForeignResultAbi 1 abi ::
                      (destination |> Option.map(participant call ParticipantRole.ForeignResultDestination 1) |> Option.toList)) |> Option.defaultValue []
              let complete = expected @ conditional @ ingressParticipants
              let actual = match account.Participants with ParticipantEvidence.Pending early -> early.Derived | ParticipantEvidence.Established rows -> rows
              if actual <> complete then
                  yield fail call "Participants" "The ordered declaration, call, context, hypothesis, actual, ABI or destination roles differ from their current model."
              for _, citizen in account.Claims do
                  if (uses |> List.collect _.Claims |> List.filter (fun (_, id) -> id = citizen)).Length <> 1 then
                      yield fail call "Claims" "A conditional claim citizen belongs to more than one invocation or role."
                  if revision.ObligationSources.TryFind citizen <> Some [actual |> List.map _.Node] then
                      yield fail call "Sources" "A claim has a different complete ordered source vector."
          for KeyValue(citizen, claim) in revision.CurrentClaims do
              match claim.Body with
              | ObligationBody.ForeignResultCoverage model ->
                  let matches = uses |> List.filter (fun account ->
                      account.Application = model.Application && List.contains (model.Role, citizen) account.Claims)
                  if matches.Length <> 1 then
                      yield fail model.Application.Call "Claims" "A current conditional claim lacks its exact invocation account."
              | _ -> ()
          for edge in revision.Edges do
              match edge.Role with
              | EdgeRole.BoundaryDomain domain when domain.ResultHypotheses <> hypotheses ->
                  yield defect "Emission.Boundary.ResultHypotheses.Domain" edge.Target "The published hypothesis census differs from its stored boundary domain."
              | EdgeRole.NumericDomain domain when domain.ForeignResultUses <> uses ->
                  yield fail edge.Target "Domain" "The published result uses differ from their stored numeric domain."
              | _ -> () ]

    // Exact recorded declaration structure, shared by callback and resource
    // replay. These readers never resolve or elaborate a source expression.
    let private boundaryQuotedRecordFields (facts: Map<NodeId, BoundaryDeclarationFact>) id =
        facts.TryFind id |> Option.bind(fun quote ->
            match quote.Form, quote.References with
            | "quotation", [record] when quote.References=quote.Children -> boundaryRecordFields facts record
            | _ -> None)

    let private boundaryQuoteBinding (facts: Map<NodeId, BoundaryDeclarationFact>) quoteId =
        let immutableBinding child ty id =
            facts.TryFind id |> Option.filter(fun binding ->
                binding.Form="binding" && binding.Numbers=[0I;0I] &&
                binding.References=[child] && binding.Children=[child] && binding.SourceType=ty)
            |> Option.map(fun binding -> id,binding)
        facts.TryFind quoteId |> Option.bind(fun quote ->
            match quote.Form, quote.References, quote.Parent with
            | "quotation", [record], Some parent when quote.Children=[record] && facts.ContainsKey record ->
                match facts.TryFind parent with
                | Some annotation when annotation.Form="annotation" && annotation.References=[quoteId] && annotation.Children=[quoteId] &&
                                       annotation.Text.IsEmpty && annotation.Numbers.IsEmpty && annotation.SourceType=quote.SourceType ->
                    annotation.Parent |> Option.bind (immutableBinding parent quote.SourceType)
                | _ -> immutableBinding quoteId quote.SourceType parent
            | _ -> None)

    let private boundaryBindingValue (facts: Map<NodeId, BoundaryDeclarationFact>) bindingId =
        facts.TryFind bindingId |> Option.bind(fun binding ->
            match binding.Form, binding.Numbers, binding.References with
            | "binding", [zero; recursive], [child] when zero=0I && recursive=0I && binding.Children=[child] ->
                facts.TryFind child |> Option.bind(fun value ->
                    if value.Parent<>Some bindingId || value.SourceType<>binding.SourceType then None else
                    match value.Form, value.References with
                    | "annotation", [inner] when value.Children=[inner] && value.Text.IsEmpty && value.Numbers.IsEmpty ->
                        facts.TryFind inner |> Option.filter(fun actual -> actual.Parent=Some child && actual.SourceType=value.SourceType)
                        |> Option.map(fun actual -> inner,actual)
                    | _ -> Some(child,value))
            | _ -> None)

    let private boundaryContext (revision: Revision) (facts: Map<NodeId,BoundaryDeclarationFact>) declaration =
        facts.TryFind declaration |> Option.bind(fun binding ->
            if binding.Form<>"binding" || binding.Numbers<>[0I;0I] then None else
            binding.Parent |> Option.bind(fun scope ->
                revision.SourceReadings.ContextHeaders.TryFind scope |> Option.filter(fun header ->
                    header.Identity=scope && header.Ports.ContainsKey OccurrencePort.ModuleDeclaration)
                |> Option.map(fun header -> scope,header)))

    let private resourceContext revision (row: BoundaryResourceDeclaration) declaration =
        boundaryContext revision row.DeclarationFacts declaration

    /// Boundary references resolve inside their owning imported declaration.
    /// Import membership is not executable residency or general ID authority.
    let private boundaryRows (revision: Revision) =
        let boundary = revision.Emission.Boundary
        let memory = revision.Emission.Memory

        let need part table node present =
            if present then [] else [ missingRow part table node ]

        let loadingFields (row: BoundaryLoading) =
            let contract = row.Contract

            [
                "Identity", contract.Identity
                "Version", contract.Version
                "Source", contract.Source
                "Library", contract.Library
                "Runtime", contract.Runtime
                "Os", contract.Os
                "Arch", contract.Arch
                "LoadAt", contract.LoadAt
                "LiveUntil", contract.LiveUntil
                "Unloading", contract.Unloading
                "ExportedLibrary", contract.ExportedLibrary
            ]

        let immutableRead (entry: BoundaryEntry) id =
            match revision.Nodes.TryFind id, revision.SourceReadings.BindingUses.TryFind id with
            | Some {
                       Kind = SemanticKind.VarRef(_, Some binding)
                   },
              Some useRow ->
                useRow.Binding = binding
                && useRow.Class = SourceBindingClass.ImmutableValue
                && (not useRow.IsProgramSlotIntent
                    || (useRow.HasProgramSlotAuthority
                        && (let identity = ProgramStorageIdentity.BindingSlot binding
                            match revision.Codata.ProgramStorage.Entries.TryFind identity,
                                  revision.Emission.Storage.ProgramStorage.Entries.TryFind identity with
                            | Some stored, Some emitted ->
                                stored = emitted
                                && stored.Shape = ProgramStorageShape.NativeEntry entry.Formation
                                && stored.SourceType = entry.SourceType
                            | _ -> false)))
                && not useRow.IsPartialApplication
                && entry.Transport.Contains binding
            | _ -> false

        let transportMember (entry: BoundaryEntry) id =
            if id = entry.Declaration then
                true
            else
                match revision.Nodes.TryFind id with
                | Some { Kind = SemanticKind.VarRef _ } -> immutableRead entry id
                | Some {
                           Kind = SemanticKind.Binding(_, false, false, None)
                           Children = [ child ]
                       } -> entry.Transport.Contains child
                | Some {
                           Kind = SemanticKind.Intrinsic {
                                                             Module = IntrinsicModule.FnPtr
                                                             Operation = "ofExtern"
                                                         }
                       } -> true
                | Some {
                           Kind = SemanticKind.Application(callee, [ operand ])
                           Children = children
                       } when id = entry.Formation ->
                    operand = entry.Operand
                    && children = [ callee; operand ]
                    && entry.Transport.Contains callee
                | Some {
                           Kind = SemanticKind.TypeAnnotation(inner, _)
                           Children = [ child ]
                       } -> inner = child && entry.Transport.Contains child
                | _ -> false

        // Passive replay of the declaration-only resource observation. These
        // facts establish no physical conversion or cleanup authority.
        let resourceDeclaration (key: NodeId) (row: BoundaryResourceDeclaration) =
            let facts = row.DeclarationFacts
            let field name id = boundaryRecordFields facts id |> Option.bind(Map.tryFind name)
            let text id = facts.TryFind id |> Option.bind (fun fact ->
                if fact.Form="string" && fact.References.IsEmpty && fact.Children.IsEmpty then List.tryExactlyOne fact.Text else None)
            let number id = facts.TryFind id |> Option.bind (fun fact ->
                if fact.Form="integer" && fact.References.IsEmpty && fact.Children.IsEmpty then List.tryExactlyOne fact.Numbers else None)
            let case name id = facts.TryFind id |> Option.bind (fun fact ->
                if (fact.Form="case" || fact.Form="settled-case") && fact.Text=[name] && fact.References=fact.Children then Some fact.References else None)
            let pointer id = case "Pointer" id |> Option.bind List.tryExactlyOne |> Option.bind number
            let integer id =
                case "Integer" id |> Option.bind List.tryExactlyOne |> Option.bind facts.TryFind |> Option.bind (fun pair ->
                    match pair.Form, pair.References with
                    | "tuple", [sign; bits] when pair.Children = pair.References ->
                        number bits |> Option.bind (fun bits ->
                            if bits <= 0I then None
                            elif case "Unsigned" sign = Some [] then Some(false, bits)
                            elif case "Signed" sign = Some [] then Some(true, bits) else None)
                    | _ -> None)
            let binding id = facts.TryFind id |> Option.filter (fun fact -> fact.Form="binding" && fact.Numbers=[0I;0I])
            let descriptorQuote record = facts.TryFind record |> Option.bind(fun fact ->
                if fact.Form<>"record" then None else
                fact.Parent |> Option.filter(fun quoteId ->
                    facts.TryFind quoteId |> Option.exists(fun quote -> quote.Form="quotation" && quote.References=[record] && quote.Children=[record])))
            let beside suffix quote declaration =
                match boundaryQuoteBinding facts quote, binding declaration with
                | Some(_,owner), Some declaration ->
                    List.tryHead declaration.Text |> Option.exists(fun name ->
                        owner.Text = [name + suffix] && owner.Parent=declaration.Parent)
                | _ -> false
            let fields = boundaryQuotedRecordFields facts row.Identity
            let ownField name = fields |> Option.bind(Map.tryFind name)
            let typed id expected = facts.TryFind id |> Option.exists (fun fact -> fact.SourceType=expected)
            let lambdaIncidence binding body formal =
                boundaryBindingValue facts binding |> Option.exists(fun (implementation,lambda) ->
                    match List.rev lambda.References with
                    | result :: reversedFormals ->
                        let formals = List.rev reversedFormals
                        lambda.Form="lambda" && lambda.References=lambda.Children && result=body &&
                        lambda.Numbers=[bigint formals.Length;0I;0I] && lambda.Text.Length=formals.Length+1 &&
                        (formal |> Option.forall(fun expected -> formals=[expected])) &&
                        (lambda.References |> List.forall(fun child ->
                            facts.TryFind child |> Option.exists(fun fact -> fact.Parent=Some implementation)))
                    | _ -> false)
            let contractMatches =
                match row.Contract.Resource with
                | BAREWire.Descriptors.ResourceProtocol.OwnedNullableReturn release ->
                    let resource = ownField "Resource"
                    let released = resource |> Option.bind (case "OwnedNullableReturn") |> Option.bind List.tryExactlyOne
                    let hypothesis = ownField "Hypothesis"
                    released |> Option.exists (fun released ->
                        field "Binding" released |> Option.bind text = Some release.Binding &&
                        field "Parameter" released |> Option.bind number = Some(bigint release.Parameter)) &&
                    hypothesis |> Option.exists (fun hypothesis ->
                        ["Identity",row.Contract.Hypothesis.Identity;"Version",row.Contract.Hypothesis.Version;"Source",row.Contract.Hypothesis.Source]
                        |> List.forall (fun (name,expected) -> not(System.String.IsNullOrWhiteSpace expected) && field name hypothesis |> Option.bind text = Some expected)) &&
                    release.Parameter=0 && row.ReleaseOrdinal=0
            let contextMatches =
                resourceContext revision row row.Acquisition |> Option.exists(fun _ ->
                    match row.Contract.Resource, binding row.Release, resourceContext revision row row.Release with
                    | BAREWire.Descriptors.ResourceProtocol.OwnedNullableReturn release, Some fact, Some(_,header) ->
                        List.tryHead fact.Text |> Option.exists(fun name -> release.Binding=header.Name+"."+name)
                    | _ -> false)
            let contextIds = [row.Acquisition;row.Release] |> List.choose (resourceContext revision row >> Option.map fst) |> Set.ofList
            let supportedFacts = facts |> Map.forall(fun _ fact ->
                (fact.References @ fact.Children |> List.forall facts.ContainsKey) &&
                (fact.Parent |> Option.forall(fun parent -> facts.ContainsKey parent || contextIds.Contains parent)))
            let abiMatches =
                field "ReturnType" row.AcquisitionDescriptor |> Option.bind pointer = Some(bigint row.PointerBits) &&
                (field "ReturnType" row.ReleaseDescriptor |> Option.exists (fun id ->
                    case "Void" id = Some [] || integer id = Some(true, 32I))) &&
                ([row.AcquisitionDescriptor;row.ReleaseDescriptor] |> List.forall(fun id ->
                    field "CallingConvention" id |> Option.bind (case "CDecl") = Some [])) &&
                (field "Parameters" row.ReleaseDescriptor |> Option.bind facts.TryFind |> Option.exists (fun parameters ->
                    match parameters.Form, parameters.References with
                    | "array",[parameter] ->
                        field "Type" parameter |> Option.bind pointer = Some(bigint row.PointerBits) &&
                        field "PassBy" parameter |> Option.bind (case "Value") = Some []
                    | _ -> false))
            let required = [row.Identity;row.Acquisition;row.AcquisitionBody;row.AcquisitionDescriptor;row.Release;row.ReleaseBody;row.ReleaseDescriptor;row.ReleaseFormal]
            [ if key<>row.Identity || row.PointerBits<=0 || not contractMatches then
                  yield defect "Emission.Boundary.ResourceDeclarations.Contract" key "The resource declaration differs from its exact immutable quotation and versioned hypothesis."
              if not (beside "ResourceDescriptor" row.Identity row.Acquisition &&
                      (descriptorQuote row.AcquisitionDescriptor |> Option.exists(fun quote -> beside "Descriptor" quote row.Acquisition)) &&
                      (descriptorQuote row.ReleaseDescriptor |> Option.exists(fun quote -> beside "Descriptor" quote row.Release))) then
                  yield defect "Emission.Boundary.ResourceDeclarations.Declaration" key "The resource account differs from its exact sibling acquisition or release declaration."
              if not contextMatches then
                  yield defect "Emission.Boundary.ResourceDeclarations.Context" key "The resource declaration lacks its exact current module context or qualified release binding."
              if not (lambdaIncidence row.Acquisition row.AcquisitionBody None && lambdaIncidence row.Release row.ReleaseBody (Some row.ReleaseFormal)) then
                  yield defect "Emission.Boundary.ResourceDeclarations.Incidence" key "The resource declaration differs from its exact original acquisition/release body or ordinal-zero release formal."
              if not abiMatches || not(typed row.Acquisition row.AcquisitionType && typed row.AcquisitionBody row.ResultType && typed row.ReleaseFormal row.HandleType) then
                  yield defect "Emission.Boundary.ResourceDeclarations.Signature" key "The resource declaration lost its exact nullable-handle/raw-pointer acquisition or unary matching raw-Void/int32 release."
              if not supportedFacts || required |> List.exists (facts.ContainsKey >> not) || row.Participants <> (facts.Keys |> Set.ofSeq) then
                  yield defect "Emission.Boundary.ResourceDeclarations.Participants" key "The resource declaration has missing or unrelated source support." ]

        let writableDeclaration (key: NodeId) (row: BoundaryWritableBufferDeclaration) =
            let facts=row.DeclarationFacts
            let field name id=boundaryRecordFields facts id |> Option.bind(Map.tryFind name)
            let text id=facts.TryFind id |> Option.bind(fun fact ->
                if fact.Form="string" && fact.References.IsEmpty && fact.Children.IsEmpty then List.tryExactlyOne fact.Text else None)
            let number id=facts.TryFind id |> Option.bind(fun fact ->
                if fact.Form="integer" && fact.References.IsEmpty && fact.Children.IsEmpty then List.tryExactlyOne fact.Numbers else None)
            let case name id=facts.TryFind id |> Option.bind(fun fact ->
                if (fact.Form="case" || fact.Form="settled-case") && fact.Text=[name] && fact.References=fact.Children then Some fact.References else None)
            let integer id=case "Integer" id |> Option.bind List.tryExactlyOne |> Option.bind facts.TryFind |> Option.bind(fun pair ->
                match pair.Form,pair.References with
                | "tuple",[sign;bits] when pair.Children=pair.References ->
                    number bits |> Option.bind(fun bits ->
                        if bits<=0I then None
                        elif case "Unsigned" sign=Some [] then Some(false,bits)
                        elif case "Signed" sign=Some [] then Some(true,bits) else None)
                | _ -> None)
            let integerType = function
                | TypeIdentity.Numeric(CarrierIdentity.Constructor {NativeKind=Some(NTUKind.NTUint _ | NTUKind.NTUuint _)},_)
                | TypeIdentity.Application({NativeKind=Some(NTUKind.NTUint _ | NTUKind.NTUuint _)},_) -> true
                | _ -> false
            let own name=boundaryQuotedRecordFields facts row.Identity |> Option.bind(Map.tryFind name)
            let hypothesis=own "Hypothesis"
            let contract=key=row.Identity && (boundaryQuoteBinding facts row.Identity |> Option.isSome) &&
                         row.Contract.Parameter=row.Parameter && row.Contract.CountParameter=row.CountParameter &&
                         own "Binding" |> Option.bind text = Some row.Contract.Binding &&
                         own "Parameter" |> Option.bind number = Some(bigint row.Parameter) &&
                         own "CountParameter" |> Option.bind number = Some(bigint row.CountParameter) &&
                         hypothesis |> Option.exists(fun hypothesis ->
                            ["Identity",row.Contract.Hypothesis.Identity;"Version",row.Contract.Hypothesis.Version;"Source",row.Contract.Hypothesis.Source]
                            |> List.forall(fun(name,value)->not(System.String.IsNullOrWhiteSpace value) && field name hypothesis |> Option.bind text=Some value))
            let context=boundaryContext revision facts row.Declaration
            let contextMatches=context |> Option.exists(fun(_,header)->facts.TryFind row.Declaration |> Option.exists(fun declaration ->
                declaration.Text |> List.tryHead |> Option.exists(fun name -> row.Contract.Binding=header.Name+"."+name)))
            let prototype= facts.TryFind row.Descriptor |> Option.bind(fun descriptor -> descriptor.Parent) |> Option.bind(fun quote ->
                boundaryQuoteBinding facts quote |> Option.filter(fun(_,owner)->
                    boundaryQuotedRecordFields facts quote |> Option.isSome &&
                    facts.TryFind row.Declaration |> Option.exists(fun declaration ->
                        declaration.Text |> List.tryHead |> Option.exists(fun name -> owner.Text=[name+"Descriptor"] && owner.Parent=declaration.Parent))))
            let incidence=boundaryBindingValue facts row.Declaration |> Option.exists(fun(implementation,lambda)->
                lambda.Form="lambda" && lambda.References=row.Formals@[row.Body] && lambda.Children=lambda.References &&
                lambda.Numbers=[bigint row.Formals.Length;0I;0I] && lambda.Text.Length=row.Formals.Length+1 &&
                lambda.References |> List.forall(fun child -> facts.TryFind child |> Option.exists(fun fact -> fact.Parent=Some implementation)))
            let ordinals=row.Parameter>=0 && row.CountParameter>=0 && row.Parameter<>row.CountParameter &&
                         (List.distinct row.Formals).Length=row.Formals.Length &&
                         List.tryItem row.Parameter row.Formals=Some row.BufferFormal && List.tryItem row.CountParameter row.Formals=Some row.CountFormal
            let parameters=field "Parameters" row.Descriptor |> Option.bind facts.TryFind |> Option.bind(fun fact ->
                if fact.Form="array" && fact.References=fact.Children && fact.References.Length=row.Formals.Length then Some fact.References else None)
            let parameter ordinal=parameters |> Option.bind(List.tryItem ordinal)
            let byteReference=parameter row.Parameter |> Option.exists(fun parameter ->
                field "Type" parameter |> Option.bind integer=Some(false,8I) && field "PassBy" parameter |> Option.bind(case "Reference")=Some [])
            let countValue=parameter row.CountParameter |> Option.exists(fun parameter ->
                field "Type" parameter |> Option.bind integer |> Option.isSome && field "PassBy" parameter |> Option.bind(case "Value")=Some [])
            let array=facts.TryFind row.BufferFormal |> Option.exists(fun fact ->
                match fact.SourceType with
                | TypeIdentity.Application(constructor,[element]) when constructor.Declaration.Name="array" || constructor.Declaration.Name="Array" -> integerType element
                | _ -> false)
            let scalar=facts.TryFind row.CountFormal |> Option.exists(fun fact -> integerType fact.SourceType)
            let contextIds=context |> Option.map fst |> Option.toList |> Set.ofList
            let support=facts |> Map.forall(fun _ fact ->
                (fact.References@fact.Children |> List.forall facts.ContainsKey) &&
                (fact.Parent |> Option.forall(fun parent -> facts.ContainsKey parent || contextIds.Contains parent)))
            [ if not contract then yield defect "Emission.Boundary.WritableBufferDeclarations.Contract" key "The writable buffer declaration differs from its immutable quotation or versioned hypothesis."
              if not contextMatches || prototype.IsNone then yield defect "Emission.Boundary.WritableBufferDeclarations.Declaration" key "The writable buffer descriptor differs from its exact qualified extern and sibling FunctionDescriptor."
              if not incidence || not ordinals then yield defect "Emission.Boundary.WritableBufferDeclarations.Ordinals" key "The writable buffer/count native ordinals differ from the complete original formal vector."
              if not(byteReference && array) then yield defect "Emission.Boundary.WritableBufferDeclarations.Element" key "The writable buffer requires its explicit unsigned-8 Reference element contract and exact integer-array formal."
              if not(countValue && scalar) then yield defect "Emission.Boundary.WritableBufferDeclarations.Count" key "The writable byte count requires its exact by-value integer formal."
              if not support || row.Participants<>(facts.Keys |> Set.ofSeq) ||
                 row.Identity::row.Declaration::row.Body::row.Descriptor::row.Formals |> List.exists(facts.ContainsKey >> not) then
                  yield defect "Emission.Boundary.WritableBufferDeclarations.Participants" key "The writable buffer declaration lost its exact immutable source support." ]

        let writableUse ((site,ordinal):NodeId*int) (row:BoundaryWritableBufferUse) =
            let rec allocation seen current =
                if Set.contains current seen then None else
                let seen=Set.add current seen
                match revision.Nodes.TryFind current with
                | Some node ->
                    match node.Kind,node.Children with
                    | SemanticKind.ArrayAllocate _,_ -> Some current
                    | SemanticKind.VarRef(_,Some binding),[] -> allocation seen binding
                    | SemanticKind.Binding(_,false,false,_),[value] -> allocation seen value
                    | SemanticKind.TypeAnnotation(value,_),[child] when value=child -> allocation seen value
                    | SemanticKind.Sequential values,children when values=children -> List.tryLast values |> Option.bind(allocation seen)
                    | _ -> None
                | None -> None
            let original=boundary.WritableBufferDeclarations.TryFind row.Declaration
            let call=boundary.Calls.TryFind site
            let storage=memory.Operations.TryFind row.Allocation |> Option.bind(function MemoryWitnessOperation.ArrayAllocation value->Some value | _->None)
            let count=revision.Emission.Numeric.Values.TryFind row.Count
            let relational=call |> Option.bind(fun call->boundary.Imports.TryFind call.Import)
                                |> Option.exists(fun imported->imported.Result=Some(BoundaryScalar.Integer(64,true)))
            let resultCount=count |> Option.bind(fun value->
                match value.Range with
                | ValueRange.Bounded(lo,hi) when lo=hi && lo>0I -> Some lo
                | _ -> None)
            let resultAccount (call:BoundaryCall) (imported:BoundaryImport) =
                match call.Result,imported.Result,resultCount with
                | None,None,_ -> call.ResultAdaptation.IsNone
                | Some(BoundaryScalar.Integer(64,true)),Some(BoundaryScalar.Integer(64,true)),Some resultCount ->
                    (revision.Emission.Numeric.ForeignResultUses |> List.filter(fun account->
                        account.Application.Call=site && account.Application.Declaration=imported.Binding)
                     |> function
                        | [account] ->
                            let application=account.Application
                            let hypothesis=application.Hypothesis |> Option.exists(fun hypothesis->
                                hypothesis.Declaration=imported.Binding && hypothesis.Lower=ForeignResultBound.Constant -1I &&
                                hypothesis.Upper=ForeignResultBound.Argument row.CountParameter &&
                                List.contains hypothesis boundary.ResultHypotheses)
                            let claims=List.map fst account.Claims=[ForeignResultProofRole.LogicalCoverage;ForeignResultProofRole.AbiNarrowing] &&
                                       (account.Claims |> List.map snd |> List.distinct).Length=2 &&
                                       (account.Claims |> List.forall(fun(role,citizen)->
                                           match revision.CurrentClaims.TryFind citizen with
                                           | Some info when List.contains info revision.Obligations ->
                                               match info.Body with
                                               | ObligationBody.ForeignResultCoverage model ->
                                                   info.Kind="foreign-result-coverage" && model.Application=application && model.Role=role &&
                                                   model.Abi=Some imported.Identity && model.AbiRange=ValueRange.Bounded(-(1I<<<63),(1I<<<63)-1I) &&
                                                   model.ResultRange=ValueRange.Bounded(-1I,resultCount) && row.Participants.Contains citizen
                                               | _ -> false
                                           | _ -> false))
                            let support=match account.Participants with
                                        | ParticipantEvidence.Established rows->rows |> List.forall(fun support->row.Participants.Contains support.Node)
                                        | ParticipantEvidence.Pending _->false
                            hypothesis && claims && support &&
                            (application.Arguments |> List.map(fun argument->argument.Index,argument.Node))=
                                (call.Arguments |> List.mapi(fun ordinal argument->ordinal,argument.Actual))
                        | _ -> false)
                | _ -> false
            let claim citizen role body =
                match revision.CurrentClaims.TryFind citizen,revision.ObligationSources.TryFind citizen with
                | Some info,Some [sources] ->
                    info.Kind="foreign-writable-buffer-"+role && info.Body=body && List.contains info revision.Obligations &&
                    List.tryHead sources=Some site &&
                    [row.Declaration;row.Buffer;row.Count;row.Allocation;row.Capacity;row.ByteFormat] |> List.forall(fun id->List.contains id sources) &&
                    original |> Option.exists(fun declaration ->
                        info.Refs=[declaration.Contract.Hypothesis.Identity;declaration.Contract.Hypothesis.Version;declaration.Contract.Hypothesis.Source])
                | _ -> false
            let account =
                match original,call with
                | Some declaration,Some call ->
                    row.Call=site && row.Parameter=ordinal && row.Parameter=declaration.Parameter && row.CountParameter=declaration.CountParameter &&
                    call.Entry.IsNone && call.Resource.IsNone &&
                    (revision.Nodes.TryFind site |> Option.exists(fun node->match node.Kind with SemanticKind.Application(callee,args)->callee=call.Callee && args=(call.Arguments |> List.map _.Actual) && node.Children=callee::args | _->false)) &&
                    (call.Arguments |> List.tryItem ordinal |> Option.exists(fun argument->argument.Actual=row.Buffer && argument.Formal=declaration.BufferFormal && argument.Abi=BoundaryScalar.WritableBytes row.Declaration && argument.Adaptation.IsNone)) &&
                    (call.Arguments |> List.tryItem row.CountParameter |> Option.exists(fun argument->argument.Actual=row.Count && argument.Formal=declaration.CountFormal && match argument.Abi with BoundaryScalar.Integer _->true | _->false)) &&
                    (boundary.Imports.TryFind call.Import |> Option.exists(fun imported ->
                        let field name=boundaryRecordFields imported.DeclarationFacts imported.Identity |> Option.bind(Map.tryFind name) |> Option.bind imported.DeclarationFacts.TryFind
                        let profile=
                            let parameters=imported.Parameters |> List.map snd
                            row.Parameter>=0 && row.CountParameter>=0 && row.Parameter<>row.CountParameter &&
                            List.tryItem row.Parameter parameters=Some(BoundaryScalar.WritableBytes row.Declaration) &&
                            (match List.tryItem row.CountParameter parameters with Some(BoundaryScalar.Integer _)->true | _->false) &&
                            (match imported.Result with None | Some(BoundaryScalar.Integer(64,true))->true | _->false)
                        imported.Binding=declaration.Declaration && imported.Identity=declaration.Descriptor && resultAccount call imported &&
                        profile && (call.Arguments |> List.map(fun argument->argument.Formal,argument.Abi))=imported.Parameters &&
                        (imported.Parameters |> List.map fst)=declaration.Formals &&
                        imported.DeclarationFacts.TryFind row.Declaration=declaration.DeclarationFacts.TryFind row.Declaration &&
                        field "CName" |> Option.exists(fun fact->fact.Form="string" && fact.Text=[imported.Symbol])))
                | _ -> false
            let layout = storage |> Option.exists(fun storage ->
                allocation Set.empty row.Buffer=Some row.Allocation && storage.Site=row.Allocation && storage.ElementBytes=1 &&
                (match storage.Element with SettledSlot.Integer(8,Some _)->true | _->false) &&
                (if relational then
                     storage.MinimumCount>0I && storage.MaximumCount=storage.MinimumCount &&
                     (revision.Emission.Numeric.Values.TryFind row.Capacity
                      |> Option.exists(fun value->value.Range=ValueRange.Bounded(storage.MinimumCount,storage.MinimumCount)))
                 else storage.MinimumCount=4I && storage.MaximumCount=4I) &&
                storage.Construction.Count.Actual=row.Capacity &&
                revision.Emission.Numeric.Elements.TryFind row.Buffer=Some storage.Element)
            let format =
                match call,storage with
                | Some call,Some storage ->
                    boundary.Imports.TryFind call.Import |> Option.exists(fun imported->
                        match boundaryRecordFields imported.DeclarationFacts row.ByteFormat,storage.Element with
                        | Some fields,SettledSlot.Integer(8,Some name) ->
                            let fact key=fields.TryFind key |> Option.bind imported.DeclarationFacts.TryFind
                            (fact "Name" |> Option.exists(fun row->row.Form="string" && row.Text=[name])) &&
                            (fact "Family" |> Option.exists(fun row->row.Form="string" && row.Text=["uint"])) &&
                            (fact "Bits" |> Option.exists(fun row->row.Form="integer" && row.Numbers=[8I]))
                        | _ -> false)
                | _ -> false
            let bounds,claims =
                match count,storage with
                | Some count,Some storage ->
                    match count.Range with
                    | ValueRange.Bounded(lo,hi) when lo=hi &&
                        (if relational then lo>0I && hi<=storage.MinimumCount else lo>=0I && hi<=4I) ->
                        true,claim row.CountCoverage "count" (ObligationBody.IntegerRepresentationCoverage(lo,hi,0I,storage.MinimumCount)) &&
                             claim row.StorageCoverage "storage" (ObligationBody.IntegerRepresentationCoverage(0I,255I,0I,255I))
                    | _ -> false,false
                | _ -> false,false
            let support = [row.Call;row.Declaration;row.Buffer;row.Count;row.Allocation;row.Capacity;row.ByteFormat;row.CountCoverage;row.StorageCoverage]
                          |> List.forall row.Participants.Contains
            let storageReason=
                if relational then "The relational writable use lacks its original fixed positive initialized byte capacity, selected byte declaration or exact live immutable alias lineage."
                else "The writable use lacks its original finite four-byte allocation, selected byte declaration or exact live immutable alias lineage."
            let boundsReason=
                if relational then "The relational writable count is not an exact positive singleton within its initialized byte capacity."
                else "The actual writable count is not a constant nonnegative byte count within the original four-byte capacity."
            [if not account then yield defect "Emission.Boundary.WritableBufferUses.Account" site "The writable use differs from its exact direct call, current result account, import, declaration or native ordinals."
             if not layout || not format then yield defect "Emission.Boundary.WritableBufferUses.Storage" site storageReason
             if not bounds then yield defect "Emission.Boundary.WritableBufferUses.Bounds" site boundsReason
             if not claims then yield defect "Emission.Boundary.WritableBufferUses.Claims" site "The writable use lacks its exact current required count/storage proof citizens and source hypothesis."
             if not support then yield defect "Emission.Boundary.WritableBufferUses.Participants" site "The writable use lost its current source, byte format or proof support."]

        let factText (facts: Map<NodeId, BoundaryDeclarationFact>) id =
            facts.TryFind id |> Option.bind (fun fact ->
                if fact.Form = "string" && fact.References.IsEmpty && fact.Children.IsEmpty then List.tryExactlyOne fact.Text else None)
        let factNumber (facts: Map<NodeId, BoundaryDeclarationFact>) id =
            facts.TryFind id |> Option.bind (fun fact ->
                if (fact.Form = "integer" || fact.Form = "unsigned-integer") && fact.References.IsEmpty && fact.Children.IsEmpty then List.tryExactlyOne fact.Numbers else None)
        let factInteger (facts: Map<NodeId, BoundaryDeclarationFact>) id =
            factCase facts "Integer" id |> Option.bind List.tryExactlyOne |> Option.bind facts.TryFind |> Option.bind (fun pair ->
                match pair.Form, pair.References with
                | "tuple", [sign; bits] when pair.Children = pair.References ->
                    factNumber facts bits |> Option.bind (fun bits ->
                        if bits <= 0I then None
                        elif factCase facts "Unsigned" sign = Some [] then Some(false, bits)
                        elif factCase facts "Signed" sign = Some [] then Some(true, bits) else None)
                | _ -> None)
        let factPointer (facts: Map<NodeId, BoundaryDeclarationFact>) id =
            factCase facts "Pointer" id |> Option.bind List.tryExactlyOne |> Option.bind (factNumber facts) |> Option.filter (fun w -> w > 0I)
        let resourceReleaseMatches (facts: Map<NodeId, BoundaryDeclarationFact>) (recId: NodeId) (release: BAREWire.Descriptors.ResourceRelease) =
            boundaryRecordFields facts recId
            |> Option.exists (fun fields ->
                (fields.TryFind "Binding" |> Option.bind (factText facts) = Some release.Binding) &&
                (fields.TryFind "Parameter" |> Option.bind (factNumber facts) = Some(bigint release.Parameter)))
        let factArrayMatches (facts: Map<NodeId, BoundaryDeclarationFact>) (arrayFactId: NodeId) expected (itemMatches: NodeId -> 'a -> bool) =
            facts.TryFind arrayFactId
            |> Option.exists (fun arr ->
                arr.Form = "array" && arr.Children = arr.References &&
                arr.References.Length = List.length expected &&
                (arr.References, expected) ||> List.forall2 itemMatches)
        let retentionReleaseMatches (facts: Map<NodeId, BoundaryDeclarationFact>) (itemId: NodeId) (expected: BAREWire.Descriptors.RetentionRelease) =
            match expected with
            | BAREWire.Descriptors.RetentionRelease.Redefinition keys ->
                factCase facts "Redefinition" itemId
                |> Option.bind List.tryExactlyOne
                |> Option.exists (fun arrId ->
                    factArrayMatches facts arrId (Array.toList keys) (fun refId k -> factNumber facts refId = Some(bigint k)))
            | BAREWire.Descriptors.RetentionRelease.OwnerRelease release ->
                factCase facts "OwnerRelease" itemId
                |> Option.bind List.tryExactlyOne
                |> Option.exists (fun recId -> resourceReleaseMatches facts recId release)
        let retentionReleasesMatch (facts: Map<NodeId, BoundaryDeclarationFact>) (arrayFactId: NodeId) (releases: BAREWire.Descriptors.RetentionRelease array) =
            factArrayMatches facts arrayFactId (Array.toList releases) (retentionReleaseMatches facts)
        let borrowInvalidationMatches (facts: Map<NodeId, BoundaryDeclarationFact>) (itemId: NodeId) (expected: BAREWire.Descriptors.BorrowInvalidation) =
            match expected with
            | BAREWire.Descriptors.BorrowInvalidation.AnyOwnerCall ->
                factCase facts "AnyOwnerCall" itemId = Some []
            | BAREWire.Descriptors.BorrowInvalidation.OwnerCall release ->
                factCase facts "OwnerCall" itemId
                |> Option.bind List.tryExactlyOne
                |> Option.exists (fun recId -> resourceReleaseMatches facts recId release)
        let importMatchesBinding (imported: BoundaryImport) (expectedBinding: string) =
            let facts = imported.DeclarationFacts
            match boundaryContext revision facts imported.Binding, facts.TryFind imported.Binding with
            | Some(_, header), Some declaration ->
                declaration.Text |> List.tryHead |> Option.exists (fun name -> header.Name + "." + name = expectedBinding)
            | _ -> false
        let hasHypothesis (facts: Map<NodeId, BoundaryDeclarationFact>) (quoteId: NodeId) (hypothesis: BAREWire.Descriptors.ExternalExecutionHypothesis) =
            boundaryQuotedRecordFields facts quoteId
            |> Option.bind (Map.tryFind "Hypothesis")
            |> Option.exists (fun hypId ->
                boundaryRecordFields facts hypId |> Option.exists (fun fields ->
                    ["Identity", hypothesis.Identity; "Version", hypothesis.Version; "Source", hypothesis.Source]
                    |> List.forall (fun (name, value) ->
                        not (System.String.IsNullOrWhiteSpace value) &&
                        (fields.TryFind name |> Option.bind (factText facts) = Some value))))
        let hasSiblingFunctionDescriptor (facts: Map<NodeId, BoundaryDeclarationFact>) (declarationId: NodeId) (descriptorId: NodeId) =
            facts.TryFind descriptorId |> Option.bind (fun descriptor -> descriptor.Parent) |> Option.bind (fun quote ->
                boundaryQuoteBinding facts quote |> Option.filter (fun (_, owner) ->
                    boundaryQuotedRecordFields facts quote |> Option.isSome &&
                    facts.TryFind declarationId |> Option.exists (fun declaration ->
                        declaration.Text |> List.tryHead |> Option.exists (fun name -> owner.Text = [name + "Descriptor"] && owner.Parent = declaration.Parent))))
            |> Option.isSome
        let isCHandleType (nullable: bool) (ty: TypeIdentity) =
            let isPtrHandle = function
                | TypeIdentity.Application(ctor, [_]) -> ctor.NativeKind = Some NTUKind.NTUptr
                | _ -> false
            if not nullable then isPtrHandle ty
            else
                match ty with
                | TypeIdentity.Application(opt, [inner]) ->
                    (opt.Declaration.Name = "option" || opt.Declaration.Name = "Option") && isPtrHandle inner
                | _ -> false
        let rec unwrapEntryFnType = function
            | TypeIdentity.Application(opt, [inner])
                when opt.Declaration.Name = "option" || opt.Declaration.Name = "Option" ->
                unwrapEntryFnType inner
            | TypeIdentity.Application(entry, [fnTy]) when entry.NativeKind = Some NTUKind.NTUfnptr ->
                Some fnTy
            | _ -> None
        let rec callbackDomainTypes = function
            | TypeIdentity.Function(TypeIdentity.Tuple(_, domains), _) -> domains
            | TypeIdentity.Function(domain, range) -> domain :: callbackDomainTypes range
            | _ -> []
        let isBorrowedCHandleFormal (imp: BoundaryImport) (formal: NodeId) (nullable: bool) =
            imp.DeclarationFacts.ContainsKey formal &&
            (imp.SourceTypes.TryFind formal |> Option.exists (isCHandleType nullable))
        let isBorrowedCallbackCHandle (imp: BoundaryImport) (formal: NodeId) (ordinal: int) (nullable: bool) =
            imp.DeclarationFacts.ContainsKey formal &&
            (imp.SourceTypes.TryFind formal
             |> Option.bind unwrapEntryFnType
             |> Option.map callbackDomainTypes
             |> Option.bind (List.tryItem ordinal)
             |> Option.exists (isCHandleType nullable))
        let closedFactSupport (facts: Map<NodeId, BoundaryDeclarationFact>) (contextIds: Set<NodeId>) =
            facts |> Map.forall (fun _ fact ->
                (fact.References @ fact.Children |> List.forall facts.ContainsKey) &&
                (fact.Parent |> Option.forall (fun parent -> facts.ContainsKey parent || contextIds.Contains parent)))
        let currentClaimWithBody (citizen: NodeId) (kind: string) predicate =
            match revision.CurrentClaims.TryFind citizen with
            | Some info when info.Kind = kind && List.contains info revision.Obligations -> predicate info.Body
            | _ -> false
        let hasEstablishedParticipants (evidence: ParticipantEvidence) (required: (ParticipantRole * NodeId) list) =
            match evidence with
            | ParticipantEvidence.Established rows ->
                not rows.IsEmpty &&
                (required |> List.forall (fun (role, node) -> rows |> List.exists (fun p -> p.Role = role && p.Node = node)))
            | ParticipantEvidence.Pending _ -> false

        let readOnlyDeclaration (key: NodeId) (row: BoundaryReadOnlyBufferDeclaration) =
            let facts = row.DeclarationFacts
            let field name id = boundaryRecordFields facts id |> Option.bind (Map.tryFind name)
            let own name = boundaryQuotedRecordFields facts row.Identity |> Option.bind (Map.tryFind name)
            let extentMatch =
                match row.Contract.Extent, row.CountParameter, row.CountFormal with
                | BAREWire.Descriptors.ReadOnlyBufferExtent.ExplicitCount countParam, Some cParam, Some cFormal ->
                    countParam = cParam && cParam >= 0 && cParam <> row.Parameter &&
                    (nonFixedFormalIndex facts row.Descriptor cParam |> Option.bind (fun fi -> List.tryItem fi row.Formals) = Some cFormal) &&
                    (own "Extent" |> Option.bind (factCase facts "ExplicitCount") |> Option.bind List.tryExactlyOne |> Option.bind (factNumber facts) = Some(bigint countParam))
                | BAREWire.Descriptors.ReadOnlyBufferExtent.UncountedNulTerminated, None, None ->
                    row.Contract.Retention = BAREWire.Descriptors.BufferRetention.DuringCall &&
                    (own "Extent" |> Option.bind (factCase facts "UncountedNulTerminated") = Some [])
                | _ -> false
            let contentMatch =
                match row.Contract.Content with
                | BAREWire.Descriptors.BorrowedContent.Utf8Text -> own "Content" |> Option.bind (factCase facts "Utf8Text") = Some []
                | BAREWire.Descriptors.BorrowedContent.RawBytes -> own "Content" |> Option.bind (factCase facts "RawBytes") = Some []
            let retentionMatch =
                match row.Contract.Retention with
                | BAREWire.Descriptors.BufferRetention.DuringCall ->
                    own "Retention" |> Option.bind (factCase facts "DuringCall") = Some []
                | BAREWire.Descriptors.BufferRetention.RetainedUntil(owner, releases) ->
                    owner <> row.Parameter && not (Array.isEmpty releases) &&
                    (nonFixedFormalIndex facts row.Descriptor owner |> Option.bind (fun fi -> List.tryItem fi row.Formals)
                     |> Option.exists (fun f -> f <> row.BufferFormal)) &&
                    (own "Retention" |> Option.bind (factCase facts "RetainedUntil") |> Option.bind List.tryExactlyOne |> Option.bind facts.TryFind
                     |> Option.exists (fun tuple ->
                         tuple.Form = "tuple" && tuple.References.Length = 2 && tuple.Children = tuple.References &&
                         factNumber facts tuple.References.[0] = Some(bigint owner) &&
                         retentionReleasesMatch facts tuple.References.[1] releases))
            let contract =
                key = row.Identity && boundaryQuoteBinding facts row.Identity |> Option.isSome &&
                row.Contract.Parameter = row.Parameter &&
                own "Binding" |> Option.bind (factText facts) = Some row.Contract.Binding &&
                own "Parameter" |> Option.bind (factNumber facts) = Some(bigint row.Parameter) &&
                hasHypothesis facts row.Identity row.Contract.Hypothesis &&
                extentMatch && contentMatch && retentionMatch
            let context = boundaryContext revision facts row.Declaration
            let contextMatches = context |> Option.exists (fun (_, header) ->
                facts.TryFind row.Declaration |> Option.exists (fun declaration ->
                    declaration.Text |> List.tryHead |> Option.exists (fun name -> row.Contract.Binding = header.Name + "." + name)))
            let incidence = boundaryBindingValue facts row.Declaration |> Option.exists (fun (implementation, lambda) ->
                lambda.Form = "lambda" && lambda.References = row.Formals @ [row.Body] && lambda.Children = lambda.References &&
                lambda.Numbers = [bigint row.Formals.Length; 0I; 0I] && lambda.Text.Length = row.Formals.Length + 1 &&
                lambda.References |> List.forall (fun child -> facts.TryFind child |> Option.exists (fun fact -> fact.Parent = Some implementation)))
            let parameters =
                descriptorParamRefs facts row.Descriptor |> Option.filter (fun refs ->
                    row.Parameter >= 0 && row.Parameter < refs.Length &&
                    (row.CountParameter |> Option.forall (fun cp -> cp >= 0 && cp <> row.Parameter && cp < refs.Length)) &&
                    (refs |> List.filter (isFixedParam facts >> not)).Length = row.Formals.Length)
            let bufferAbiOk p =
                let isPointerValue =
                    field "Type" p |> Option.bind (factPointer facts) |> Option.isSome &&
                    field "PassBy" p |> Option.bind (factCase facts "Value") = Some []
                let isReadOnlyU8Ref =
                    field "Type" p |> Option.bind (factInteger facts) = Some(false, 8I) &&
                    field "PassBy" p |> Option.bind (factCase facts "ReadOnlyReference") = Some []
                isPointerValue || isReadOnlyU8Ref
            let ordinals =
                match parameters with
                | Some paramRefs ->
                    row.Parameter >= 0 && (List.distinct row.Formals).Length = row.Formals.Length &&
                    (nonFixedFormalIndex facts row.Descriptor row.Parameter |> Option.bind (fun fi -> List.tryItem fi row.Formals) = Some row.BufferFormal) &&
                    (List.tryItem row.Parameter paramRefs |> Option.exists bufferAbiOk) &&
                    (match row.CountParameter, row.CountFormal with
                     | None, None -> true
                     | Some cp, Some cf ->
                         cf <> row.BufferFormal &&
                         (nonFixedFormalIndex facts row.Descriptor cp |> Option.bind (fun fi -> List.tryItem fi row.Formals) = Some cf)
                     | _ -> false)
                | None -> false
            let countAbiOk =
                match parameters, row.CountParameter with
                | None, _ -> false
                | Some _, None -> true
                | Some paramRefs, Some cp ->
                    List.tryItem cp paramRefs |> Option.exists (fun p ->
                        not (isFixedParam facts p) &&
                        field "Type" p |> Option.bind (factInteger facts) |> Option.isSome &&
                        field "PassBy" p |> Option.bind (factCase facts "Value") = Some [])
            let contextIds = context |> Option.map fst |> Option.toList |> Set.ofList
            let requiredNodes = row.Identity :: row.Declaration :: row.Body :: row.Descriptor :: row.Formals
            let requiredRoles =
                [ ParticipantRole.ReadOnlyBufferDeclaration, row.Identity
                  ParticipantRole.ReadOnlyBufferFormal, row.BufferFormal ] @
                (row.CountFormal |> Option.toList |> List.map (fun cf -> ParticipantRole.ReadOnlyBufferFormal, cf))
            [ if not contract then
                  yield defect "Emission.Boundary.ReadOnlyBufferDeclarations.Contract" key "The read-only buffer declaration differs from its immutable quotation or versioned hypothesis."
              if not contextMatches || not (hasSiblingFunctionDescriptor facts row.Declaration row.Descriptor) then
                  yield defect "Emission.Boundary.ReadOnlyBufferDeclarations.Declaration" key "The read-only buffer descriptor differs from its exact qualified extern and sibling FunctionDescriptor."
              if not incidence || not ordinals || not countAbiOk then
                  yield defect "Emission.Boundary.ReadOnlyBufferDeclarations.Ordinals" key "The read-only buffer native ordinals differ from the complete original formal vector."
              if not (closedFactSupport facts contextIds) ||
                 (requiredNodes |> List.exists (facts.ContainsKey >> not)) ||
                 not (hasEstablishedParticipants row.Participants requiredRoles) then
                  yield defect "Emission.Boundary.ReadOnlyBufferDeclarations.Participants" key "The read-only buffer declaration lost its exact immutable source support." ]

        let readOnlyUse ((site, ordinal): NodeId * int) (row: BoundaryReadOnlyBufferUse) =
            let original = boundary.ReadOnlyBufferDeclarations.TryFind row.Declaration
            let call = boundary.Calls.TryFind site
            let account =
                match original, call with
                | Some declaration, Some call ->
                    let resourceAllowed =
                        match call.Resource with
                        | None -> true
                        | Some(BoundaryResourceUse.AcquireNullable _) -> call.ResultAdaptation.IsNone
                        | Some(BoundaryResourceUse.ReleaseOwned _) -> false
                    row.Call = site && row.Parameter = ordinal && row.Parameter = declaration.Parameter &&
                    row.Copies = 0 && call.Entry.IsNone && resourceAllowed &&
                    not (boundary.WritableBufferUses.ContainsKey(site, ordinal)) &&
                    (nonFixedFormalIndex declaration.DeclarationFacts declaration.Descriptor ordinal
                     |> Option.bind (fun fi -> List.tryItem fi call.Arguments)
                     |> Option.exists (fun argument ->
                        argument.Actual = row.Buffer && argument.Formal = declaration.BufferFormal &&
                        argument.Abi = BoundaryScalar.ReadOnlyBytes row.Declaration && argument.Adaptation.IsNone)) &&
                    (boundary.Imports.TryFind call.Import |> Option.exists (fun imported ->
                        imported.Binding = declaration.Declaration && imported.Identity = declaration.Descriptor &&
                        (call.Arguments |> List.map (fun a -> a.Formal, a.Abi)) = imported.Parameters &&
                        (imported.Parameters |> List.map fst) = declaration.Formals))
                | _ -> false
            let crossingOk =
                match original, call, row.Crossing with
                | Some declaration, Some call, BoundaryReadOnlyBufferCrossing.ExplicitZeroCopy(countParam, countNode, extentCapacity, extentCoverage) ->
                    match declaration.Contract.Extent, declaration.CountParameter, declaration.CountFormal with
                    | BAREWire.Descriptors.ReadOnlyBufferExtent.ExplicitCount expectedParam, Some cp, Some countFormal when expectedParam = countParam && cp = countParam ->
                        let countArgOk =
                            nonFixedFormalIndex declaration.DeclarationFacts declaration.Descriptor countParam
                            |> Option.bind (fun fi -> List.tryItem fi call.Arguments)
                            |> Option.exists (fun argument ->
                                argument.Actual = countNode && argument.Formal = countFormal &&
                                match argument.Abi with BoundaryScalar.Integer _ -> true | _ -> false)
                        let rangeOk =
                            match revision.Emission.Numeric.Values.TryFind countNode with
                            | Some carrier ->
                                match carrier.Range with
                                | ValueRange.Bounded(lo, hi) ->
                                    lo >= 0I && lo <= hi && hi <= extentCapacity &&
                                    currentClaimWithBody extentCoverage "foreign-readonly-buffer-extent" (function
                                        | ObligationBody.ZeroCopyBufferExtent model ->
                                            model.Call = site && model.Declaration = row.Declaration && model.Parameter = ordinal &&
                                            model.CountParameter = countParam && model.Buffer = row.Buffer && model.Count = countNode &&
                                            model.MinimumCount = lo && model.MaximumCount = hi && model.ExtentCapacity = extentCapacity &&
                                            model.ElementBytes > 0 && model.CountCoverage = extentCoverage
                                        | _ -> false)
                                | _ -> false
                            | None -> false
                        countArgOk && rangeOk
                    | _ -> false
                | Some declaration, Some _, BoundaryReadOnlyBufferCrossing.StaticImageNulBorrowed(poolEntry, staticOrigin, byteLength, terminationProof) ->
                    declaration.Contract.Extent = BAREWire.Descriptors.ReadOnlyBufferExtent.UncountedNulTerminated &&
                    declaration.Contract.Retention = BAREWire.Descriptors.BufferRetention.DuringCall &&
                    byteLength >= 0I &&
                    (match revision.StaticStringPool with
                     | Some pool when poolEntry >= 0 && poolEntry < pool.Entries.Length ->
                         let entry = pool.Entries.[poolEntry]
                         let bytesOk =
                             entry.Offset >= 0 && entry.Length >= 0 && entry.StorageLength >= entry.Length + 1 &&
                             entry.Offset + entry.StorageLength <= pool.Bytes.Length &&
                             bigint entry.Length = byteLength &&
                             (seq { for i in entry.Offset .. entry.Offset + entry.Length - 1 -> pool.Bytes.[i] } |> Seq.forall (fun b -> b <> 0uy)) &&
                             pool.Bytes.[entry.Offset + entry.Length] = 0uy
                         bytesOk && List.contains staticOrigin entry.NodeIds
                     | _ -> false) &&
                    currentClaimWithBody terminationProof "foreign-uncounted-path-termination" (function
                        | ObligationBody.UncountedPathTermination model ->
                            model.Call = site && model.Declaration = row.Declaration && model.Parameter = ordinal &&
                            model.Source = row.Buffer && model.Mode = UncountedPathStagingMode.StaticImageZeroCopy poolEntry &&
                            model.ByteLength = byteLength && model.RequiresNoInteriorNul && model.RequiresTrailingNul
                        | _ -> false)
                | Some declaration, Some _, BoundaryReadOnlyBufferCrossing.CallScopedNulStaged(stagingBuffer, capacity, byteLength, terminationProof) ->
                    declaration.Contract.Extent = BAREWire.Descriptors.ReadOnlyBufferExtent.UncountedNulTerminated &&
                    declaration.Contract.Retention = BAREWire.Descriptors.BufferRetention.DuringCall &&
                    byteLength >= 0I && bigint capacity = byteLength + 1I && stagingBuffer <> row.Buffer &&
                    currentClaimWithBody terminationProof "foreign-uncounted-path-termination" (function
                        | ObligationBody.UncountedPathTermination model ->
                            model.Call = site && model.Declaration = row.Declaration && model.Parameter = ordinal &&
                            model.Source = row.Buffer && model.Mode = UncountedPathStagingMode.CallScopedStaged(stagingBuffer, capacity) &&
                            model.ByteLength = byteLength && model.RequiresNoInteriorNul && model.RequiresTrailingNul
                        | _ -> false)
                | _ -> false
            let retentionOk =
                match original with
                | Some declaration ->
                    currentClaimWithBody row.RetentionProof "foreign-buffer-retention-domination" (function
                        | ObligationBody.BufferRetentionDomination model ->
                            model.Call = site && model.Declaration = row.Declaration &&
                            model.Buffer = row.Buffer && model.Residence = row.Residence && model.AcquireOrder >= 0 &&
                            match declaration.Contract.Retention, model.Mode with
                            | BAREWire.Descriptors.BufferRetention.DuringCall, BufferRetentionMode.DuringCall ->
                                row.Retirements.IsEmpty && model.RetirementOrders.IsEmpty
                            | BAREWire.Descriptors.BufferRetention.RetainedUntil(ownerParam, releases), BufferRetentionMode.RetainedUntilOwner(mOwner, mCount) ->
                                ownerParam = mOwner && not (Array.isEmpty releases) &&
                                not row.Retirements.IsEmpty && mCount = row.Retirements.Length &&
                                model.RetirementOrders.Length = row.Retirements.Length &&
                                (model.RetirementOrders |> List.forall (fun r -> r > model.AcquireOrder))
                            | _ -> false
                        | _ -> false)
                | None -> false
            let requiredParticipants =
                [ ParticipantRole.ReadOnlyBufferCall, site
                  ParticipantRole.ReadOnlyBufferDeclaration, row.Declaration
                  ParticipantRole.ReadOnlyBufferActual, row.Buffer
                  ParticipantRole.ReadOnlyBufferResidence, row.Residence ] @
                (row.Retirements |> List.map (fun r -> ParticipantRole.ReadOnlyBufferRetirement, r))
            [ if not account then
                  yield defect "Emission.Boundary.ReadOnlyBufferUses.Account" site "The read-only buffer use differs from its exact direct call, zero-copy requirement, or declaration."
              if not crossingOk then
                  yield defect "Emission.Boundary.ReadOnlyBufferUses.Crossing" site "The read-only buffer crossing failed its explicit-count extent or zero-interior-NUL termination contract."
              if not retentionOk then
                  yield defect "Emission.Boundary.ReadOnlyBufferUses.Retention" site "The read-only buffer retention failed storage residence domination or retirement proof."
              if not (hasEstablishedParticipants row.Participants requiredParticipants) then
                  yield defect "Emission.Boundary.ReadOnlyBufferUses.Participants" site "The read-only buffer use lacks established participant evidence." ]

        let borrowedViewDeclaration (key: NodeId) (row: BoundaryBorrowedResultViewDeclaration) =
            let facts = row.DeclarationFacts
            let own name = boundaryQuotedRecordFields facts row.Identity |> Option.bind (Map.tryFind name)
            let contentMatch =
                match row.Contract.Content with
                | BAREWire.Descriptors.BorrowedContent.Utf8Text -> own "Content" |> Option.bind (factCase facts "Utf8Text") = Some []
                | BAREWire.Descriptors.BorrowedContent.RawBytes -> own "Content" |> Option.bind (factCase facts "RawBytes") = Some []
            let extentMatch =
                match row.Contract.Extent with
                | BAREWire.Descriptors.BorrowedExtent.NulTerminated ->
                    own "Extent" |> Option.bind (factCase facts "NulTerminated") = Some []
                | BAREWire.Descriptors.BorrowedExtent.CompanionCall(binding, args) ->
                    own "Extent" |> Option.bind (factCase facts "CompanionCall") |> Option.bind List.tryExactlyOne |> Option.bind facts.TryFind
                    |> Option.exists (fun tuple ->
                        tuple.Form = "tuple" && tuple.References.Length = 2 && tuple.Children = tuple.References &&
                        factText facts tuple.References.[0] = Some binding &&
                        factArrayMatches facts tuple.References.[1] (Array.toList args) (fun refId argOrd -> factNumber facts refId = Some(bigint argOrd)))
            let invalidatedByMatch =
                not (Array.isEmpty row.Contract.InvalidatedBy) &&
                (own "InvalidatedBy" |> Option.exists (fun arrId ->
                    factArrayMatches facts arrId (Array.toList row.Contract.InvalidatedBy) (borrowInvalidationMatches facts)))
            let contract =
                key = row.Identity && boundaryQuoteBinding facts row.Identity |> Option.isSome &&
                row.Contract.Owner = row.OwnerParameter &&
                own "Binding" |> Option.bind (factText facts) = Some row.Contract.Binding &&
                own "Owner" |> Option.bind (factNumber facts) = Some(bigint row.OwnerParameter) &&
                hasHypothesis facts row.Identity row.Contract.Hypothesis &&
                contentMatch && extentMatch && invalidatedByMatch
            let context = boundaryContext revision facts row.Declaration
            let contextMatches = context |> Option.exists (fun (_, header) ->
                facts.TryFind row.Declaration |> Option.exists (fun declaration ->
                    declaration.Text |> List.tryHead |> Option.exists (fun name -> row.Contract.Binding = header.Name + "." + name)))
            let ordinals =
                (List.distinct row.Formals).Length = row.Formals.Length &&
                (descriptorParamRefs facts row.Descriptor |> Option.exists (fun refs ->
                    (refs |> List.filter (isFixedParam facts >> not)).Length = row.Formals.Length)) &&
                (nonFixedFormalIndex facts row.Descriptor row.OwnerParameter
                 |> Option.bind (fun fi -> List.tryItem fi row.Formals) = Some row.OwnerFormal)
            let contextIds = context |> Option.map fst |> Option.toList |> Set.ofList
            let requiredNodes = row.Identity :: row.Declaration :: row.Body :: row.Descriptor :: row.Formals
            [ if not contract then
                  yield defect "Emission.Boundary.BorrowedResultViewDeclarations.Contract" key "The borrowed result view declaration differs from its immutable quotation or versioned hypothesis."
              if not contextMatches || not (hasSiblingFunctionDescriptor facts row.Declaration row.Descriptor) then
                  yield defect "Emission.Boundary.BorrowedResultViewDeclarations.Declaration" key "The borrowed result view declaration differs from its exact qualified extern and sibling FunctionDescriptor."
              if not ordinals then
                  yield defect "Emission.Boundary.BorrowedResultViewDeclarations.Ordinals" key "The borrowed result view owner ordinal disagrees with the formal parameter vector."
              if not (closedFactSupport facts contextIds) ||
                 (requiredNodes |> List.exists (facts.ContainsKey >> not)) ||
                 not (hasEstablishedParticipants row.Participants [ ParticipantRole.BorrowedResultViewDeclaration, row.Identity; ParticipantRole.BorrowedResultViewOwner, row.OwnerFormal ]) then
                  yield defect "Emission.Boundary.BorrowedResultViewDeclarations.Participants" key "The borrowed result view declaration lost its exact immutable source support." ]

        let rec exprOrigin (seen: Set<NodeId>) (id: NodeId) =
            if Set.contains id seen then id else
            let seen = Set.add id seen
            match revision.Nodes.TryFind id with
            | Some { Kind = SemanticKind.TypeAnnotation(inner, _) }
            | Some { Kind = SemanticKind.EagerExpr inner } -> exprOrigin seen inner
            | Some { Kind = SemanticKind.VarRef(_, Some inner) } ->
                match revision.Nodes.TryFind inner with
                | Some { Kind = SemanticKind.Binding(_, false, _, _) }
                | Some { Kind = SemanticKind.PatternBinding _ } -> exprOrigin seen inner
                | _ -> id
            | Some { Kind = SemanticKind.Binding(_, false, _, _); Children = [value] } -> exprOrigin seen value
            | Some { Kind = SemanticKind.Sequential items } when not items.IsEmpty -> exprOrigin seen (List.last items)
            | Some { Kind = SemanticKind.StringByteBorrow source } -> exprOrigin seen source
            | _ -> id

        let sameExprOrigin (left: NodeId) (right: NodeId) =
            let leftOrigin = exprOrigin Set.empty left
            let rightOrigin = exprOrigin Set.empty right
            leftOrigin = rightOrigin ||
            match revision.Nodes.TryFind leftOrigin, revision.Nodes.TryFind rightOrigin with
            | Some { Kind = SemanticKind.Literal leftLiteral }, Some { Kind = SemanticKind.Literal rightLiteral } ->
                leftLiteral = rightLiteral
            | _ -> false

        let borrowedViewUse (key: NodeId) (row: BoundaryBorrowedResultViewUse) =
            let original = boundary.BorrowedResultViewDeclarations.TryFind row.Declaration
            let call = boundary.Calls.TryFind row.Call
            let account =
                key = row.Call && row.NullToNoneBoundary &&
                match original, call with
                | Some declaration, Some call ->
                    (nonFixedFormalIndex declaration.DeclarationFacts declaration.Descriptor declaration.OwnerParameter
                     |> Option.bind (fun fi -> List.tryItem fi call.Arguments)
                     |> Option.exists (fun arg -> arg.Actual = row.Owner && arg.Formal = declaration.OwnerFormal)) &&
                    (boundary.Imports.TryFind call.Import |> Option.exists (fun imported ->
                        imported.Binding = declaration.Declaration && imported.Identity = declaration.Descriptor)) &&
                    (match declaration.Contract.Extent with
                     | BAREWire.Descriptors.BorrowedExtent.CompanionCall(binding, args) ->
                         match row.CompanionCall |> Option.bind boundary.Calls.TryFind with
                         | Some compCall ->
                             compCall.Site <> call.Site &&
                             (boundary.Imports.TryFind compCall.Import |> Option.exists (fun compImport -> importMatchesBinding compImport binding)) &&
                             compCall.Arguments.Length = args.Length &&
                             row.CompanionArguments.Length = args.Length &&
                             (List.zip3 (Array.toList args) row.CompanionArguments compCall.Arguments
                              |> List.forall (fun (argOrd, compArgId, compOperand) ->
                                  compOperand.Actual = compArgId &&
                                  (nonFixedFormalIndex declaration.DeclarationFacts declaration.Descriptor argOrd
                                   |> Option.bind (fun fi -> List.tryItem fi call.Arguments)
                                   |> Option.exists (fun borrowArg -> sameExprOrigin borrowArg.Actual compArgId))))
                         | None -> false
                     | BAREWire.Descriptors.BorrowedExtent.NulTerminated ->
                         row.CompanionCall.IsNone && row.CompanionArguments.IsEmpty)
                | _ -> false
            let frontierOk =
                row.CallOrder >= 0 && not row.Invalidations.IsEmpty &&
                row.Invalidations.Length = row.InvalidationOrders.Length &&
                row.Reads.Length = row.ReadOrders.Length &&
                (row.InvalidationOrders |> List.forall (fun inv -> inv > row.CallOrder)) &&
                (row.ReadOrders |> List.forall (fun rd -> rd >= row.CallOrder && (row.InvalidationOrders |> List.forall (fun inv -> rd < inv)))) &&
                currentClaimWithBody row.ScopeProof "foreign-borrowed-view-scope" (function
                    | ObligationBody.BorrowedResultViewScope model ->
                        model.Call = row.Call && model.Declaration = row.Declaration &&
                        model.Owner = row.Owner && model.View = row.View &&
                        model.CallOrder = row.CallOrder && model.InvalidationOrders = row.InvalidationOrders &&
                        model.ReadOrders = row.ReadOrders && model.NullToNoneBoundary
                    | _ -> false)
            let requiredParticipants =
                [ ParticipantRole.BorrowedResultViewCall, row.Call
                  ParticipantRole.BorrowedResultViewDeclaration, row.Declaration
                  ParticipantRole.BorrowedResultViewOwner, row.Owner ] @
                (row.Invalidations |> List.map (fun inv -> ParticipantRole.BorrowedResultViewInvalidation, inv)) @
                (row.Reads |> List.map (fun rd -> ParticipantRole.BorrowedResultViewRead, rd))
            [ if not account then
                  yield defect "Emission.Boundary.BorrowedResultViewUses.Account" row.Call "The borrowed result view use lacks boundary NULL-to-None enforcement, owner alignment, or companion measurement."
              if not frontierOk then
                  yield defect "Emission.Boundary.BorrowedResultViewUses.Frontier" row.Call "The borrowed result view read exceeds its owner invalidation frontier or lacks a matching scope proof."
              if not (hasEstablishedParticipants row.Participants requiredParticipants) then
                  yield defect "Emission.Boundary.BorrowedResultViewUses.Participants" row.Call "The borrowed result view use lacks established participant evidence." ]

        let countedEntryArrayCheck (key: NodeId) (row: BoundaryCountedEntryArray) =
            let facts = row.DeclarationFacts
            let own name = boundaryQuotedRecordFields facts row.Identity |> Option.bind (Map.tryFind name)
            let elementMatches =
                own "Element" |> Option.exists (fun elemId ->
                    match row.Contract.Element with
                    | BAREWire.Descriptors.CountedElement.Text ->
                        factCase facts "Text" elemId = Some []
                    | BAREWire.Descriptors.CountedElement.NullableText ->
                        factCase facts "NullableText" elemId = Some []
                    | BAREWire.Descriptors.CountedElement.Handle marker ->
                        not (System.String.IsNullOrWhiteSpace marker) &&
                        (factCase facts "Handle" elemId |> Option.bind List.tryExactlyOne |> Option.bind (factText facts) = Some marker)
                    | BAREWire.Descriptors.CountedElement.NullableHandle marker ->
                        not (System.String.IsNullOrWhiteSpace marker) &&
                        (factCase facts "NullableHandle" elemId |> Option.bind List.tryExactlyOne |> Option.bind (factText facts) = Some marker))
            let contractOk =
                key = row.Identity && boundaryQuoteBinding facts row.Identity |> Option.isSome &&
                row.Contract.Parameter = row.Parameter &&
                row.Contract.Argument >= 0 && row.Contract.CountArgument >= 0 && row.Contract.Argument <> row.Contract.CountArgument &&
                own "Binding" |> Option.bind (factText facts) = Some row.Contract.Binding &&
                own "Parameter" |> Option.bind (factNumber facts) = Some(bigint row.Parameter) &&
                own "Argument" |> Option.bind (factNumber facts) = Some(bigint row.Contract.Argument) &&
                own "CountArgument" |> Option.bind (factNumber facts) = Some(bigint row.Contract.CountArgument) &&
                elementMatches
            let invocationOk =
                boundary.CallbackInvocations.TryFind row.Invocation |> Option.exists (fun inv ->
                    inv.Import = row.Import && inv.Parameter = row.Parameter &&
                    inv.Contract.Binding = row.Contract.Binding)
            let contextIds =
                boundaryQuoteBinding facts row.Identity
                |> Option.bind (fun (bindingId, _) -> boundaryContext revision facts bindingId)
                |> Option.map fst
                |> Option.toList
                |> Set.ofList
            [ if not contractOk || not invocationOk then
                  yield defect "Emission.Boundary.CountedEntryArrays.Contract" key "The counted entry array descriptor differs from its immutable quotation or callback invocation."
              if not (closedFactSupport facts contextIds) ||
                 not (hasEstablishedParticipants row.Participants [ ParticipantRole.CountedEntryArrayDeclaration, row.Identity; ParticipantRole.CountedEntryArrayInvocation, row.Invocation ]) then
                  yield defect "Emission.Boundary.CountedEntryArrays.Participants" key "The counted entry array lacks established source support." ]

        let isPowerOfTwoInt (value: int) =
            value > 0 && (value &&& (value - 1)) = 0

        let sharedBufferScalarByteWidth (repr: BAREWire.Hardware.Repr) =
            BAREWire.Platform.SharedBufferPlacement.viewElementWidth repr

        let sharedBufferViewElementFits (p: BAREWire.Platform.SharedBufferPlacement) =
            let width = sharedBufferScalarByteWidth p.ViewLayout.Element
            width > 0 && p.MeasuredElementSize >= width && p.MeasuredElementSize % width = 0 &&
            p.LayoutAlignment > 0 && p.MeasuredElementSize % p.LayoutAlignment = 0 &&
            p.ViewLayout.Alignment >= width && p.LayoutAlignment >= width &&
            p.ViewLayout.Alignment % width = 0

        let sharedBufferStructFieldsGeometryOk (p: BAREWire.Platform.SharedBufferPlacement) =
            let layout = p.StructLayout.Layout
            layout.Fields.Length > 0 &&
            (layout.Fields |> Array.forall (fun field ->
                let width = sharedBufferScalarByteWidth field.Repr
                match BAREWire.Hardware.Abi.tryFieldEnd field.Offset width field.Count with
                | Some endOffset ->
                    endOffset <= layout.Size &&
                    field.Offset % width = 0 &&
                    p.LayoutAlignment >= width
                | None -> false))

        let sharedBufferStructFieldsNonOverlapping (p: BAREWire.Platform.SharedBufferPlacement) =
            let layout = p.StructLayout.Layout
            let n = layout.Fields.Length
            (layout.Fields |> Array.forall (fun field -> not (System.String.IsNullOrWhiteSpace field.Name))) &&
            ([ for i in 0 .. n - 1 do
                   for j in i + 1 .. n - 1 do
                       let fi = layout.Fields[i]
                       let fj = layout.Fields[j]
                       let endI = BAREWire.Hardware.Abi.tryFieldEnd fi.Offset (sharedBufferScalarByteWidth fi.Repr) fi.Count
                       let endJ = BAREWire.Hardware.Abi.tryFieldEnd fj.Offset (sharedBufferScalarByteWidth fj.Repr) fj.Count
                       match endI, endJ with
                       | Some ei, Some ej ->
                           yield fi.Name <> fj.Name && (ei <= fj.Offset || ej <= fi.Offset)
                       | _ ->
                           yield false ]
             |> List.forall id)

        let sharedBufferValidAccess (access: string) =
            access = "ReadOnly" || access = "WriteOnly" || access = "ReadWrite" || access = "ExclusiveMutable"

        let sharedBufferViewAccessMatches (p: BAREWire.Platform.SharedBufferPlacement) =
            match p.SpaceDescriptor.Access with
            | "ReadOnly" -> p.ViewLayout.Access = BAREWire.Hardware.AccessKind.ReadOnly
            | "WriteOnly" -> p.ViewLayout.Access = BAREWire.Hardware.AccessKind.WriteOnly
            | "ReadWrite" | "ExclusiveMutable" -> p.ViewLayout.Access = BAREWire.Hardware.AccessKind.ReadWrite
            | _ -> false

        let sharedBufferFieldAccessMatches (p: BAREWire.Platform.SharedBufferPlacement) =
            p.StructLayout.Layout.Fields |> Array.forall (fun field ->
                match p.SpaceDescriptor.Access with
                | "ReadOnly" -> field.Access = BAREWire.Hardware.AccessKind.ReadOnly
                | "WriteOnly" -> field.Access = BAREWire.Hardware.AccessKind.WriteOnly
                | "ReadWrite" | "ExclusiveMutable" ->
                    field.Access = BAREWire.Hardware.AccessKind.ReadOnly || field.Access = BAREWire.Hardware.AccessKind.ReadWrite
                | _ -> false)

        let sharedBufferByteOrderValid (byteOrder: string) =
            byteOrder = "little" || byteOrder = "big"

        let sharedBufferMemoryRegionValid (region: BAREWire.Hardware.MemoryRegionKind) =
            region = BAREWire.Hardware.MemoryRegionKind.SRAM ||
            region = BAREWire.Hardware.MemoryRegionKind.DMA ||
            region = BAREWire.Hardware.MemoryRegionKind.Flash ||
            region = BAREWire.Hardware.MemoryRegionKind.Peripheral

        let rec unwrapFactId (facts: Map<NodeId, BoundaryDeclarationFact>) (seen: Set<NodeId>) (id: NodeId) =
            if seen.Contains id then id else
            match facts.TryFind id with
            | Some { Form = "quotation" | "annotation" | "reference"; References = [ inner ] } ->
                unwrapFactId facts (seen.Add id) inner
            | Some { Form = "binding"; Numbers = [ n0; n1 ]; Children = children } when n0 = 0I && n1 = 0I && not children.IsEmpty ->
                unwrapFactId facts (seen.Add id) (List.last children)
            | _ -> id

        let factTextUnwrapped (facts: Map<NodeId, BoundaryDeclarationFact>) (id: NodeId) =
            let targetId = unwrapFactId facts Set.empty id
            match facts.TryFind targetId with
            | Some fact when (fact.Form = "string" || fact.Form = "case" || fact.Form = "settled-case") && fact.References.IsEmpty && fact.Children.IsEmpty ->
                List.tryExactlyOne fact.Text
            | _ -> None

        let factNumberUnwrapped (facts: Map<NodeId, BoundaryDeclarationFact>) (id: NodeId) =
            let rec eval (seen: Set<NodeId>) (curId: NodeId) =
                if seen.Contains curId then None else
                let targetId = unwrapFactId facts seen curId
                match facts.TryFind targetId with
                | Some fact when (fact.Form = "integer" || fact.Form = "unsigned-integer") && fact.References.IsEmpty && fact.Children.IsEmpty ->
                    List.tryExactlyOne fact.Numbers
                | Some { Form = "application"; References = [ funcId; argId ] } ->
                    let fnTarget = unwrapFactId facts (seen.Add targetId) funcId
                    match facts.TryFind fnTarget with
                    | Some { Form = "intrinsic"; Text = [ _; "op_UnaryNegation" ] } ->
                        eval (seen.Add targetId) argId |> Option.map (~-)
                    | Some { Form = "intrinsic" } ->
                        eval (seen.Add targetId) argId
                    | _ -> None
                | _ -> None
            eval Set.empty id

        let rec factBool (facts: Map<NodeId, BoundaryDeclarationFact>) (seen: Set<NodeId>) (id: NodeId) =
            if seen.Contains id then None else
            let targetId = unwrapFactId facts seen id
            match facts.TryFind targetId with
            | Some { Form = "boolean"; Numbers = [ n ] } -> Some (n <> 0I)
            | _ -> None

        let factOptionUnwrapped (facts: Map<NodeId, BoundaryDeclarationFact>) (id: NodeId) =
            let targetId = unwrapFactId facts Set.empty id
            match facts.TryFind targetId with
            | Some fact when (fact.Form = "case" || fact.Form = "settled-case") && fact.Text = [ "None" ] && fact.References.IsEmpty ->
                Some None
            | Some fact when (fact.Form = "case" || fact.Form = "settled-case") && fact.Text = [ "Some" ] && fact.References.Length = 1 ->
                Some (Some fact.References[0])
            | _ -> None

        let factElementsUnwrapped (facts: Map<NodeId, BoundaryDeclarationFact>) (id: NodeId) =
            let targetId = unwrapFactId facts Set.empty id
            match facts.TryFind targetId with
            | Some fact when (fact.Form = "array" || fact.Form = "list") && fact.Children = fact.References ->
                Some fact.References
            | _ -> None

        let recordFieldsAt (facts: Map<NodeId, BoundaryDeclarationFact>) (_seen: Set<NodeId>) (id: NodeId) =
            let targetId = unwrapFactId facts Set.empty id
            boundaryRecordFields facts targetId

        let sharedBufferQuotedDeclarationMatches (row: BoundarySharedBufferPlacementDeclaration) =
            let p = row.Placement
            let s = p.SpaceDescriptor
            let facts = row.DeclarationFacts
            let quoteBindingOk =
                (boundaryQuoteBinding facts row.Identity |> Option.map fst) = Some row.Declaration
            let placementFieldsOk =
                match recordFieldsAt facts Set.empty row.Identity with
                | Some flds ->
                    (flds.TryFind "Name" |> Option.bind (factTextUnwrapped facts) = Some p.Name) &&
                    (flds.TryFind "SpaceDescriptor" |> Option.map (unwrapFactId facts Set.empty) = Some (unwrapFactId facts Set.empty row.SpaceDescriptorNode)) &&
                    (flds.TryFind "SpaceOffset" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.SpaceOffset)) &&
                    (flds.TryFind "StructLayout" |> Option.map (unwrapFactId facts Set.empty) = Some (unwrapFactId facts Set.empty row.StructDescriptorNode)) &&
                    (flds.TryFind "ViewLayout" |> Option.map (unwrapFactId facts Set.empty) = Some (unwrapFactId facts Set.empty row.ViewDescriptorNode)) &&
                    (flds.TryFind "MeasuredElementSize" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.MeasuredElementSize)) &&
                    (flds.TryFind "LayoutAlignment" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.LayoutAlignment)) &&
                    (flds.TryFind "LayoutByteOrder" |> Option.bind (factTextUnwrapped facts) = Some p.LayoutByteOrder) &&
                    (flds.TryFind "HasRawPointerFields" |> Option.bind (factBool facts Set.empty) = Some p.HasRawPointerFields) &&
                    (flds.TryFind "HasVerifiedExports" |> Option.bind (factBool facts Set.empty) = Some p.HasVerifiedExports) &&
                    (flds.TryFind "MappedDepth" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.MappedDepth)) &&
                    (flds.TryFind "FirstUseDepth" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.FirstUseDepth)) &&
                    (flds.TryFind "LastUseDepth" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.LastUseDepth)) &&
                    (flds.TryFind "LibraryRetentionEndDepth" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.LibraryRetentionEndDepth)) &&
                    (flds.TryFind "UnmapDepth" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.UnmapDepth)) &&
                    (flds.TryFind "LeakedAtExit" |> Option.bind (factBool facts Set.empty) = Some p.LeakedAtExit) &&
                    (flds.TryFind "ConcurrentClefMutation" |> Option.bind (factBool facts Set.empty) = Some p.ConcurrentClefMutation) &&
                    (flds.TryFind "LibraryMutatesBuffer" |> Option.bind (factBool facts Set.empty) = Some p.LibraryMutatesBuffer) &&
                    (flds.TryFind "OverlappingMutableShare" |> Option.bind (factBool facts Set.empty) = Some p.OverlappingMutableShare) &&
                    (flds.TryFind "MaxAccessedElementIndex" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.MaxAccessedElementIndex))
                | None -> false
            let spaceDescriptorFieldsOk =
                match recordFieldsAt facts Set.empty row.SpaceDescriptorNode with
                | Some flds ->
                    (flds.TryFind "Space" |> Option.bind (factTextUnwrapped facts) = Some s.Space) &&
                    (flds.TryFind "MemoryRegion" |> Option.bind (factTextUnwrapped facts) = Some s.MemoryRegion) &&
                    (flds.TryFind "Access" |> Option.bind (factTextUnwrapped facts) = Some s.Access) &&
                    (flds.TryFind "ByteOrder" |> Option.bind (factTextUnwrapped facts) = Some s.ByteOrder) &&
                    (flds.TryFind "ElementSize" |> Option.bind (factNumberUnwrapped facts) = Some (bigint s.ElementSize)) &&
                    (flds.TryFind "ElementCount" |> Option.bind (factNumberUnwrapped facts) = Some (bigint s.ElementCount)) &&
                    (flds.TryFind "RegionByteExtent" |> Option.bind (factNumberUnwrapped facts) = Some (bigint s.RegionByteExtent)) &&
                    (flds.TryFind "RegionAlignment" |> Option.bind (factNumberUnwrapped facts) = Some (bigint s.RegionAlignment)) &&
                    (flds.TryFind "RegionLifetimeDepth" |> Option.bind (factNumberUnwrapped facts) = Some (bigint s.RegionLifetimeDepth)) &&
                    (flds.TryFind "LibraryRetentionDepth" |> Option.bind (factNumberUnwrapped facts) = Some (bigint s.LibraryRetentionDepth))
                | None -> false
            let bitFieldMatches (bfNodeId: NodeId) (bf: BAREWire.Hardware.BitFieldDescriptor) =
                match recordFieldsAt facts Set.empty bfNodeId with
                | Some bfFlds ->
                    (bfFlds.TryFind "Name" |> Option.bind (factTextUnwrapped facts) = Some bf.Name) &&
                    (bfFlds.TryFind "Position" |> Option.bind (factNumberUnwrapped facts) = Some (bigint bf.Position)) &&
                    (bfFlds.TryFind "Width" |> Option.bind (factNumberUnwrapped facts) = Some (bigint bf.Width)) &&
                    (bfFlds.TryFind "Access" |> Option.bind (factTextUnwrapped facts) = Some bf.Access)
                | None -> false
            let structFieldMatches (fNodeId: NodeId) (df: BAREWire.Hardware.FieldDescriptor) =
                match recordFieldsAt facts Set.empty fNodeId with
                | Some ff ->
                    let bitFieldsOk =
                        match ff.TryFind "BitFields" |> Option.bind (factElementsUnwrapped facts) with
                        | None -> df.BitFields.Length = 0
                        | Some bfNodes ->
                            bfNodes.Length = df.BitFields.Length &&
                            (List.zip bfNodes (Array.toList df.BitFields)
                             |> List.forall (fun (bfId, bf) -> bitFieldMatches bfId bf))
                    (ff.TryFind "Name" |> Option.bind (factTextUnwrapped facts) = Some df.Name) &&
                    (ff.TryFind "Offset" |> Option.bind (factNumberUnwrapped facts) = Some (bigint df.Offset)) &&
                    (ff.TryFind "Repr" |> Option.bind (factTextUnwrapped facts) = Some df.Repr) &&
                    (ff.TryFind "Count" |> Option.bind (factNumberUnwrapped facts) = Some (bigint df.Count)) &&
                    (ff.TryFind "Access" |> Option.bind (factTextUnwrapped facts) = Some df.Access) &&
                    bitFieldsOk
                | None -> false
            let structFieldsOk =
                match recordFieldsAt facts Set.empty row.StructDescriptorNode with
                | Some flds ->
                    let flexOk =
                        match p.StructLayout.FlexibleArray, flds.TryFind "FlexibleArray" with
                        | None, None -> true
                        | None, Some faId -> factOptionUnwrapped facts faId = Some None
                        | Some fa, Some faId ->
                            match factOptionUnwrapped facts faId |> Option.flatten |> Option.bind (recordFieldsAt facts Set.empty) with
                            | Some faFlds ->
                                (faFlds.TryFind "Name" |> Option.bind (factTextUnwrapped facts) = Some fa.Name) &&
                                (faFlds.TryFind "Offset" |> Option.bind (factNumberUnwrapped facts) = Some (bigint fa.Offset)) &&
                                (faFlds.TryFind "Repr" |> Option.bind (factTextUnwrapped facts) = Some fa.Repr) &&
                                (faFlds.TryFind "Access" |> Option.bind (factTextUnwrapped facts) = Some fa.Access) &&
                                (faFlds.TryFind "CountField" |> Option.bind (factTextUnwrapped facts) = Some fa.CountField) &&
                                (faFlds.TryFind "CountRule" |> Option.bind (factTextUnwrapped facts) = Some fa.CountRule)
                            | None -> false
                        | Some _, None -> false
                    let layoutRecordOk =
                        match flds.TryFind "Layout" |> Option.bind (recordFieldsAt facts Set.empty) with
                        | Some lFlds ->
                            let fieldsArrayOk =
                                match lFlds.TryFind "Fields" |> Option.bind (factElementsUnwrapped facts) with
                                | Some fNodes when fNodes.Length = p.StructLayout.Layout.Fields.Length ->
                                    List.zip fNodes (Array.toList p.StructLayout.Layout.Fields)
                                    |> List.forall (fun (fId, df) -> structFieldMatches fId df)
                                | _ -> false
                            (lFlds.TryFind "Size" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.StructLayout.Layout.Size)) &&
                            (lFlds.TryFind "Alignment" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.StructLayout.Layout.Alignment)) &&
                            fieldsArrayOk
                        | None -> false
                    (flds.TryFind "Name" |> Option.bind (factTextUnwrapped facts) = Some p.StructLayout.Name) &&
                    (flds.TryFind "MayAlias" |> Option.bind (factBool facts Set.empty) = Some p.StructLayout.MayAlias) &&
                    flexOk &&
                    layoutRecordOk
                | None -> false
            let viewFieldsOk =
                match recordFieldsAt facts Set.empty row.ViewDescriptorNode with
                | Some flds ->
                    (flds.TryFind "Schema" |> Option.bind (factTextUnwrapped facts) = Some p.ViewLayout.Schema) &&
                    (flds.TryFind "Element" |> Option.bind (factTextUnwrapped facts) = Some p.ViewLayout.Element) &&
                    (flds.TryFind "Alignment" |> Option.bind (factNumberUnwrapped facts) = Some (bigint p.ViewLayout.Alignment)) &&
                    (flds.TryFind "Access" |> Option.bind (factTextUnwrapped facts) = Some p.ViewLayout.Access)
                | None -> false
            let spaceNodeFieldsOk =
                match recordFieldsAt facts Set.empty row.SpaceNode with
                | Some flds ->
                    let baseOk =
                        match row.Space.Base, flds.TryFind "Base" |> Option.bind (factOptionUnwrapped facts) with
                        | None, Some None -> true
                        | Some expectedBase, Some (Some baseNodeId) ->
                            factNumberUnwrapped facts baseNodeId = Some (bigint expectedBase)
                        | _ -> false
                    (flds.TryFind "Name" |> Option.bind (factTextUnwrapped facts) = Some row.Space.Name) &&
                    (flds.TryFind "Kind" |> Option.bind (factTextUnwrapped facts) = Some row.Space.Kind) &&
                    (flds.TryFind "Capacity" |> Option.bind (factNumberUnwrapped facts) = Some (bigint row.Space.Capacity)) &&
                    (flds.TryFind "Alignment" |> Option.bind (factNumberUnwrapped facts) = Some (bigint row.Space.Alignment)) &&
                    (flds.TryFind "Granularity" |> Option.bind (factNumberUnwrapped facts) = Some (bigint row.Space.Granularity)) &&
                    (flds.TryFind "Growth" |> Option.bind (factTextUnwrapped facts) = Some row.Space.Growth) &&
                    (flds.TryFind "Access" |> Option.bind (factTextUnwrapped facts) = Some row.Space.Access) &&
                    baseOk &&
                    (flds.TryFind "Notes" |> Option.bind (factTextUnwrapped facts) = Some row.Space.Notes) &&
                    (flds.TryFind "MapKind" |> Option.bind (factTextUnwrapped facts) = Some row.Space.MapKind) &&
                    (flds.TryFind "Since" |> Option.bind (factTextUnwrapped facts) = Some row.Space.Since) &&
                    (flds.TryFind "Until" |> Option.bind (factTextUnwrapped facts) = Some row.Space.Until)
                | None -> false
            let bufferSchemaNodeFieldsOk =
                match recordFieldsAt facts Set.empty row.BufferSchemaNode with
                | Some flds ->
                    (flds.TryFind "Name" |> Option.bind (factTextUnwrapped facts) = Some row.BufferSchema.Name) &&
                    (flds.TryFind "Schema" |> Option.bind (factTextUnwrapped facts) = Some row.BufferSchema.Schema) &&
                    (flds.TryFind "Capacity" |> Option.bind (factNumberUnwrapped facts) = Some (bigint row.BufferSchema.Capacity)) &&
                    (flds.TryFind "Framing" |> Option.bind (factTextUnwrapped facts) = Some row.BufferSchema.Framing) &&
                    (flds.TryFind "Delimiter" |> Option.bind (factNumberUnwrapped facts) = Some (bigint row.BufferSchema.Delimiter)) &&
                    (flds.TryFind "TrimDelimiter" |> Option.bind (factBool facts Set.empty) = Some row.BufferSchema.TrimDelimiter) &&
                    (flds.TryFind "Space" |> Option.bind (factTextUnwrapped facts) = Some row.BufferSchema.Space) &&
                    (flds.TryFind "Lifetime" |> Option.bind (factTextUnwrapped facts) = Some row.BufferSchema.Lifetime) &&
                    (flds.TryFind "Access" |> Option.bind (factTextUnwrapped facts) = Some row.BufferSchema.Access) &&
                    (flds.TryFind "Slot" |> Option.bind (factNumberUnwrapped facts) = Some (bigint row.BufferSchema.Slot))
                | None -> false
            let regionDescriptorNodeFieldsOk =
                let r = row.RegionDescriptor
                match recordFieldsAt facts Set.empty row.RegionDescriptorNode with
                | Some flds ->
                    let relOk =
                        match r.Release, flds.TryFind "Release" |> Option.bind (factOptionUnwrapped facts) with
                        | None, Some None -> true
                        | Some expectedRel, Some (Some relNodeId) -> factTextUnwrapped facts relNodeId = Some expectedRel
                        | _ -> false
                    let syncOk =
                        match flds.TryFind "Sync" |> Option.bind (factElementsUnwrapped facts) with
                        | Some syncNodes ->
                            (syncNodes |> List.choose (factTextUnwrapped facts)) = Array.toList r.Sync &&
                            syncNodes.Length = r.Sync.Length
                        | None -> false
                    let foreignUsesOk =
                        match flds.TryFind "ForeignUses" |> Option.bind (factElementsUnwrapped facts) with
                        | Some fuNodes ->
                            (fuNodes |> List.choose (factTextUnwrapped facts)) = Array.toList r.ForeignUses &&
                            fuNodes.Length = r.ForeignUses.Length
                        | None -> false
                    (flds.TryFind "Placement" |> Option.bind (factTextUnwrapped facts) = Some r.Placement) &&
                    (flds.TryFind "Acquire" |> Option.bind (factTextUnwrapped facts) = Some r.Acquire) &&
                    relOk &&
                    syncOk &&
                    foreignUsesOk
                | None -> false
            quoteBindingOk &&
            placementFieldsOk &&
            spaceDescriptorFieldsOk &&
            structFieldsOk &&
            viewFieldsOk &&
            spaceNodeFieldsOk &&
            bufferSchemaNodeFieldsOk &&
            regionDescriptorNodeFieldsOk

        let boundaryDomainPlatformPremises =
            revision.Edges
            |> List.choose (fun edge ->
                match edge.Role with
                | EdgeRole.BoundaryDomain domain -> domain.Platform
                | _ -> None)

        let allSharedBufferPlacementRows =
            boundary.SharedBufferPlacements
            |> Map.toList
            |> List.sortBy (fun (k, _) -> NodeId.value k)
            |> List.map snd

        let allSharedBufferPlacements =
            allSharedBufferPlacementRows
            |> List.map _.Placement
            |> List.toArray

        let allSharedBufferRegions =
            allSharedBufferPlacementRows
            |> List.map _.RegionDescriptor
            |> List.toArray

        let sharedBufferPlatformDescription (row: BoundarySharedBufferPlacementDeclaration) : BAREWire.Platform.PlatformDescription =
            let spaces =
                allSharedBufferPlacementRows
                |> List.map _.Space
                |> List.distinctBy _.Name
                |> List.toArray
            let buffers =
                allSharedBufferPlacementRows
                |> List.map _.BufferSchema
                |> List.distinctBy _.Name
                |> List.toArray
            let core : BAREWire.Platform.TargetCore =
                { Os = "linux"
                  Arch = "generic"
                  WordSizeBits = 64
                  Endianness = row.PlatformEndianness
                  Runtime = "libc"
                  Triple = ""
                  CpuModel = ""
                  Widths = [||]
                  Representations = [||] }
            let emptyLifecycle : BAREWire.Platform.LifecycleFacts =
                { Clocks = [||]; Resets = [||]; Entry = ""; Teardown = ""; Persistence = "" }
            { Id = "shared-buffer-platform"
              DisplayName = "shared-buffer-platform"
              Substrate = ""
              Core = Some core
              Spaces = spaces
              ProgramLifetime = None
              Buffers = buffers
              Surfaces = [||]
              Transports = [||]
              Lifecycle = emptyLifecycle
              Notes = [||]
              Limits = [||] }

        let sharedBufferObligationFormMatches
            (row: BoundarySharedBufferPlacementDeclaration)
            (spaceExtentObOpt: BAREWire.Platform.Obligation option)
            (ob: BAREWire.Platform.Obligation)
            (expectedFindingKind: string)
            (expectedFormKind: string) =
            let p = row.Placement
            let s = p.SpaceDescriptor
            let desc = sharedBufferPlatformDescription row
            let expectedAll = BAREWire.Platform.Obligations.sharedBufferObligations desc allSharedBufferPlacements
            let placementIdxOpt =
                allSharedBufferPlacementRows
                |> List.tryFindIndex (fun r -> r.Identity = row.Identity)
            let smtRefutation = BAREWire.Platform.Obligations.smtLib ob
            let smtPremises = BAREWire.Platform.Obligations.smtLibPremises ob
            let smtUnpinned = BAREWire.Platform.Obligations.smtLibUnpinned ob
            let smtClauses = BAREWire.Platform.Obligations.smtLibClauseNonVacuity ob
            not (System.String.IsNullOrWhiteSpace ob.Id) &&
            ob.Logic = BAREWire.Platform.Logic.QfLia &&
            ob.Kind = expectedFindingKind &&
            ob.Form.Kind = expectedFormKind &&
            not (System.String.IsNullOrWhiteSpace smtRefutation) &&
            not (System.String.IsNullOrWhiteSpace smtPremises) &&
            not (System.String.IsNullOrWhiteSpace smtUnpinned) &&
            smtClauses.Length > 0 &&
            (if expectedFormKind = BAREWire.Platform.FormKind.SharedBufferSpaceExtent then
                 let sameSpaceRows =
                     allSharedBufferPlacementRows
                     |> List.filter (fun r -> r.Placement.SpaceDescriptor.Space = s.Space)
                 let distinctNames = sameSpaceRows |> List.map (fun r -> r.Placement.Name) |> List.distinct
                 ob.Form.A = row.Space.Capacity &&
                 ob.Form.A > 0L &&
                 ob.Form.B = 0L &&
                 ob.Form.Names.Length > 0 &&
                 ob.Form.Values.Length = ob.Form.Names.Length * 2 &&
                 (Array.distinct ob.Form.Names).Length = ob.Form.Names.Length &&
                 Set.ofArray ob.Form.Names = Set.ofList distinctNames &&
                 Array.contains p.Name ob.Form.Names &&
                 ([ 0 .. ob.Form.Names.Length - 1 ] |> List.forall (fun i ->
                     let name = ob.Form.Names[i]
                     sameSpaceRows |> List.exists (fun q ->
                         q.Placement.Name = name &&
                         q.Placement.SpaceOffset >= 0L &&
                         q.Placement.SpaceDescriptor.RegionByteExtent > 0 &&
                         ob.Form.Values[2 * i] = q.Placement.SpaceOffset &&
                         ob.Form.Values[2 * i + 1] = int64 q.Placement.SpaceDescriptor.RegionByteExtent &&
                         q.Placement.SpaceOffset <= ob.Form.A - int64 q.Placement.SpaceDescriptor.RegionByteExtent))) &&
                 (sameSpaceRows |> List.forall (fun q -> q.Placement.SpaceDescriptor.RegionByteExtent > 0)) &&
                 (sameSpaceRows |> List.sumBy (fun q -> int64 q.Placement.SpaceDescriptor.RegionByteExtent)) <= ob.Form.A
             else
                 match placementIdxOpt with
                 | Some idx when 4 * idx + 3 < expectedAll.Length ->
                     let perPlacementExpected = expectedAll[4 * idx .. 4 * idx + 3]
                     let formMatches =
                         perPlacementExpected
                         |> Array.exists (fun exp ->
                             exp.Kind = expectedFindingKind &&
                             exp.Form.Kind = expectedFormKind &&
                             exp.Form = ob.Form)
                     if expectedFormKind = BAREWire.Platform.FormKind.SharedBufferExtent then
                         formMatches &&
                         (match spaceExtentObOpt with
                          | Some spaceOb ->
                              ob.Form.Values.Length = 9 &&
                              ob.Form.Values[4] = spaceOb.Form.A &&
                              ob.Form.Values[5] = row.BufferSchema.Capacity &&
                              spaceOb.Form.A = row.Space.Capacity
                          | None -> false)
                     else
                         formMatches
                 | _ -> false)

        let sharedBufferPlacementCheck (key: NodeId) (row: BoundarySharedBufferPlacementDeclaration) =
            let p = row.Placement
            let s = p.SpaceDescriptor
            let layout = p.StructLayout.Layout
            let facts = row.DeclarationFacts
            let nodeOrFact id = revision.Nodes.ContainsKey id || facts.ContainsKey id
            let requiredNodes =
                [ row.Identity; row.Declaration; row.SpaceNode; row.BufferSchemaNode
                  row.SpaceDescriptorNode; row.StructDescriptorNode; row.ViewDescriptorNode; row.RegionDescriptorNode ]
            let platformPremiseConsistent =
                sharedBufferByteOrderValid row.PlatformEndianness &&
                row.Space.Name = s.Space &&
                row.RegionDescriptor.Placement = p.Name &&
                not boundaryDomainPlatformPremises.IsEmpty &&
                (allSharedBufferPlacementRows |> List.forall (fun other ->
                    other.PlatformEndianness = row.PlatformEndianness &&
                    (other.Space.Name <> row.Space.Name || other.Space = row.Space) &&
                    (other.BufferSchema.Name <> row.BufferSchema.Name || other.BufferSchema = row.BufferSchema))) &&
                (boundaryDomainPlatformPremises |> List.forall (fun premise ->
                    premise.Endianness = Some row.PlatformEndianness &&
                    List.contains row.Space premise.Spaces &&
                    List.contains row.BufferSchema premise.Buffers &&
                    List.contains row.RegionDescriptor premise.SharedBufferRegions))
            let desc = sharedBufferPlatformDescription row
            let bareCheckFindings =
                Array.append
                    (BAREWire.Platform.Check.checkSharedBuffers desc allSharedBufferPlacements)
                    (BAREWire.Platform.Check.checkSharedBufferRegions allSharedBufferPlacements allSharedBufferRegions)
            let subjectMatchesPlacement (subject: string) =
                let trimmedSubj = if isNull subject then "" else subject.Trim()
                let trimmedName = if isNull p.Name then "" else p.Name.Trim()
                let trimmedSpace = if isNull s.Space then "" else s.Space.Trim()
                System.String.IsNullOrWhiteSpace trimmedName ||
                System.String.IsNullOrWhiteSpace trimmedSubj ||
                trimmedSubj = trimmedName ||
                trimmedSubj = trimmedSpace ||
                trimmedSubj = ("shared-buffer:" + trimmedName) ||
                trimmedSubj = "shared-buffer-region"
            let noBareFinding kind =
                not (bareCheckFindings |> Array.exists (fun f -> f.Kind = kind && subjectMatchesPlacement f.Subject))
            let nameUnique =
                (allSharedBufferPlacements |> Array.filter (fun o -> o.Name = p.Name)).Length = 1
            let accountOk =
                key = row.Identity &&
                not (System.String.IsNullOrWhiteSpace p.Name) &&
                not (System.String.IsNullOrWhiteSpace s.Space) &&
                nameUnique &&
                platformPremiseConsistent &&
                sharedBufferQuotedDeclarationMatches row &&
                (requiredNodes |> List.forall nodeOrFact) &&
                (facts |> Map.forall (fun _ fact ->
                    (fact.References @ fact.Children |> List.forall nodeOrFact) &&
                    (fact.Parent |> Option.forall (fun parent -> nodeOrFact parent || revision.SourceReadings.ContextHeaders.ContainsKey parent))))
            let structFieldsOk =
                sharedBufferStructFieldsGeometryOk p &&
                sharedBufferStructFieldsNonOverlapping p
            let layoutOk =
                noBareFinding BAREWire.Platform.FindingKind.SharedBufferLayoutInvalid &&
                not p.HasRawPointerFields &&
                not (BAREWire.Platform.SharedBufferPlacement.structHasRawPointerFields p.StructLayout) &&
                p.HasVerifiedExports &&
                p.MeasuredElementSize > 0 && layout.Size > 0 &&
                layout.Size = p.MeasuredElementSize && s.ElementSize = p.MeasuredElementSize &&
                isPowerOfTwoInt p.LayoutAlignment && isPowerOfTwoInt s.RegionAlignment &&
                isPowerOfTwoInt row.Space.Alignment && row.Space.Alignment >= s.RegionAlignment &&
                layout.Alignment = p.LayoutAlignment && p.ViewLayout.Alignment = p.LayoutAlignment &&
                p.MeasuredElementSize % p.LayoutAlignment = 0 &&
                s.RegionAlignment >= p.LayoutAlignment && s.RegionAlignment % p.LayoutAlignment = 0 &&
                p.SpaceOffset >= 0L && p.SpaceOffset % int64 s.RegionAlignment = 0L &&
                sharedBufferByteOrderValid s.ByteOrder && s.ByteOrder = p.LayoutByteOrder &&
                s.ByteOrder = row.PlatformEndianness &&
                sharedBufferMemoryRegionValid s.MemoryRegion &&
                BAREWire.Platform.SharedBufferPlacement.spaceKindMatches row.Space.Kind s.MemoryRegion &&
                not (System.String.IsNullOrWhiteSpace p.ViewLayout.Schema) &&
                (row.BufferSchema.Name = p.ViewLayout.Schema || row.BufferSchema.Schema = p.ViewLayout.Schema) &&
                row.BufferSchema.Space = s.Space &&
                sharedBufferViewElementFits p &&
                structFieldsOk
            let requiredBytes = int64 s.ElementCount * int64 p.MeasuredElementSize
            let endsAfter (q: BAREWire.Platform.SharedBufferPlacement) (offset: int64) =
                let length = int64 q.SpaceDescriptor.RegionByteExtent
                length > 0L && (q.SpaceOffset > System.Int64.MaxValue - length || offset < q.SpaceOffset + length)
            let sameSpaceDisjoint =
                boundary.SharedBufferPlacements |> Map.forall (fun otherKey otherRow ->
                    otherKey = key ||
                    otherRow.Placement.SpaceDescriptor.Space <> s.Space ||
                    not (endsAfter otherRow.Placement p.SpaceOffset && endsAfter p otherRow.Placement.SpaceOffset))
            let extentOk =
                noBareFinding BAREWire.Platform.FindingKind.SharedBufferExtentInvalid &&
                row.Space.Capacity > 0L &&
                s.ElementSize > 0 && s.ElementCount > 0 && s.RegionByteExtent > 0 &&
                requiredBytes <= int64 System.Int32.MaxValue &&
                int64 s.RegionByteExtent >= requiredBytes &&
                row.BufferSchema.Capacity >= int64 s.RegionByteExtent &&
                p.SpaceOffset >= 0L &&
                p.SpaceOffset <= row.Space.Capacity - int64 s.RegionByteExtent &&
                p.MaxAccessedElementIndex >= 0 && p.MaxAccessedElementIndex < s.ElementCount &&
                sameSpaceDisjoint
            let lifetimeOk =
                noBareFinding BAREWire.Platform.FindingKind.SharedBufferLifetimeInvalid &&
                s.RegionLifetimeDepth > 0 && s.LibraryRetentionDepth >= 0 &&
                s.RegionLifetimeDepth <= s.LibraryRetentionDepth &&
                p.MappedDepth >= 0 && p.MappedDepth <= p.FirstUseDepth &&
                p.FirstUseDepth <= p.LastUseDepth &&
                p.LastUseDepth <= p.LibraryRetentionEndDepth &&
                p.LibraryRetentionEndDepth < p.UnmapDepth &&
                not p.LeakedAtExit
            let exclusivityOk =
                noBareFinding BAREWire.Platform.FindingKind.SharedBufferConflictingAccess &&
                sharedBufferValidAccess s.Access &&
                BAREWire.Platform.SharedBufferPlacement.spaceAccessMatches row.Space.Access s.Access &&
                BAREWire.Platform.SharedBufferPlacement.spaceAccessMatches row.BufferSchema.Access s.Access &&
                sharedBufferViewAccessMatches p &&
                sharedBufferFieldAccessMatches p &&
                not (s.Access = "ReadOnly" && p.LibraryMutatesBuffer) &&
                not p.ConcurrentClefMutation && not p.OverlappingMutableShare
            let resolvedObligations =
                row.Obligations |> List.choose (fun obId ->
                    match revision.CurrentClaims.TryFind obId with
                    | Some info when List.contains info revision.Obligations ->
                        match info.Body with
                        | ObligationBody.SharedBufferPlacementObligation ob
                            when info.Id = ob.Id && info.Kind = ob.Kind && info.Logic = ob.Logic ->
                            Some ob
                        | _ -> None
                    | _ -> None)
            let spaceExtentObOpt =
                resolvedObligations
                |> List.tryFind (fun ob -> ob.Form.Kind = BAREWire.Platform.FormKind.SharedBufferSpaceExtent)
            let hasForm findingKind formKind =
                resolvedObligations |> List.exists (fun ob -> sharedBufferObligationFormMatches row spaceExtentObOpt ob findingKind formKind)
            let allFormsValid =
                resolvedObligations |> List.forall (fun ob ->
                    sharedBufferObligationFormMatches row spaceExtentObOpt ob BAREWire.Platform.FindingKind.SharedBufferLayoutInvalid BAREWire.Platform.FormKind.SharedBufferLayout ||
                    sharedBufferObligationFormMatches row spaceExtentObOpt ob BAREWire.Platform.FindingKind.SharedBufferExtentInvalid BAREWire.Platform.FormKind.SharedBufferExtent ||
                    sharedBufferObligationFormMatches row spaceExtentObOpt ob BAREWire.Platform.FindingKind.SharedBufferExtentInvalid BAREWire.Platform.FormKind.SharedBufferSpaceExtent ||
                    sharedBufferObligationFormMatches row spaceExtentObOpt ob BAREWire.Platform.FindingKind.SharedBufferLifetimeInvalid BAREWire.Platform.FormKind.SharedBufferLifetime ||
                    sharedBufferObligationFormMatches row spaceExtentObOpt ob BAREWire.Platform.FindingKind.SharedBufferConflictingAccess BAREWire.Platform.FormKind.SharedBufferExclusivity)
            let obligationsOk =
                not row.Obligations.IsEmpty &&
                (List.distinct row.Obligations).Length = row.Obligations.Length &&
                resolvedObligations.Length = row.Obligations.Length &&
                allFormsValid &&
                hasForm BAREWire.Platform.FindingKind.SharedBufferLayoutInvalid BAREWire.Platform.FormKind.SharedBufferLayout &&
                hasForm BAREWire.Platform.FindingKind.SharedBufferExtentInvalid BAREWire.Platform.FormKind.SharedBufferExtent &&
                hasForm BAREWire.Platform.FindingKind.SharedBufferExtentInvalid BAREWire.Platform.FormKind.SharedBufferSpaceExtent &&
                hasForm BAREWire.Platform.FindingKind.SharedBufferLifetimeInvalid BAREWire.Platform.FormKind.SharedBufferLifetime &&
                hasForm BAREWire.Platform.FindingKind.SharedBufferConflictingAccess BAREWire.Platform.FormKind.SharedBufferExclusivity
            let participantsOk =
                match row.Participants with
                | ParticipantEvidence.Established ps ->
                    not ps.IsEmpty &&
                    (requiredNodes |> List.forall (fun n -> ps |> List.exists (fun part -> part.Node = n)))
                | ParticipantEvidence.Pending _ -> false
            [ if not accountOk then
                  yield defect "Emission.Boundary.SharedBufferPlacements.Account" key "The shared-buffer placement declaration lacks its identity, referenced declaration nodes, or closed declaration facts."
              if not layoutOk then
                  yield defect "Emission.Boundary.SharedBufferPlacements.Layout" key "The shared-buffer placement failed FS9220 pointer-free StructDescriptor, alignment, byte-order, or verified-export invariants."
              if not extentOk then
                  yield defect "Emission.Boundary.SharedBufferPlacements.Extent" key "The shared-buffer placement failed FS9221 positive extent, capacity bound, or element index invariants."
              if not lifetimeOk then
                  yield defect "Emission.Boundary.SharedBufferPlacements.Lifetime" key "The shared-buffer placement failed FS9222 region lifetime domination, mapped/retention/unmap depth ordering, or leak-free invariants."
              if not exclusivityOk then
                  yield defect "Emission.Boundary.SharedBufferPlacements.Exclusivity" key "The shared-buffer placement failed FS9223 access exclusivity or ReadOnly mutation invariants."
              if not obligationsOk then
                  yield defect "Emission.Boundary.SharedBufferPlacements.Obligations" key "The shared-buffer placement lacks its complete FS9220-FS9223 SharedBufferPlacementObligation claims in CurrentClaims."
              if not participantsOk then
                  yield defect "Emission.Boundary.SharedBufferPlacements.Participants" key "The shared-buffer placement declaration lacks established participant evidence." ]

        let elementTypeMatchesStructLayout (elementType: TypeIdentity) (structDesc: BAREWire.Hardware.StructDescriptor) =
            let shortName (s: string) =
                match s.LastIndexOf '.' with
                | -1 -> s
                | idx -> s.Substring(idx + 1)
            match elementType with
            | TypeIdentity.Application(ctor, []) when ctor.NativeKind.IsNone ->
                let tName = ctor.Declaration.Name
                let qualName =
                    if ctor.Declaration.Module.IsEmpty then tName
                    else (String.concat "." ctor.Declaration.Module) + "." + tName
                let sName = structDesc.Name
                let nameMatches =
                    if sName.Contains "." then
                        qualName = sName || tName = sName
                    else
                        tName = sName || shortName tName = sName
                not (System.String.IsNullOrWhiteSpace tName) &&
                not (System.String.IsNullOrWhiteSpace sName) &&
                nameMatches &&
                (match revision.Emission.Numeric.Layouts.TryFind elementType with
                 | Some(SettledLayout.Record(fields, Some sz, Some al)) ->
                     sz = structDesc.Layout.Size &&
                     al = structDesc.Layout.Alignment &&
                     fields.Length = structDesc.Layout.Fields.Length &&
                     (List.zip fields (Array.toList structDesc.Layout.Fields)
                      |> List.forall (fun (sf, df) ->
                          let elemWidth = sharedBufferScalarByteWidth df.Repr
                          let expectedByteSize = BAREWire.Hardware.Abi.tryFieldEnd 0 elemWidth df.Count
                          let slotMatches =
                              match df.Repr, sf.Slot with
                              | _ when df.Count > 1 ->
                                  match expectedByteSize with
                                  | Some b -> sf.Slot = SettledSlot.InlineBytes(b, elemWidth)
                                  | None -> false
                              | ("f32" | "f64"), SettledSlot.Real bits -> bits = elemWidth * 8
                              | "bool", SettledSlot.Bool -> true
                              | ("u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "u64" | "i64" | "usize" | "isize"), SettledSlot.Integer(bits, _) ->
                                  bits = elemWidth * 8
                              | _, SettledSlot.InlineBytes(bytes, align) ->
                                  Some bytes = expectedByteSize && align = elemWidth
                              | _ -> false
                          elemWidth > 0 &&
                          sf.Name = df.Name &&
                          sf.Offset = Some df.Offset &&
                          sf.Size = expectedByteSize &&
                          sf.Align = Some elemWidth &&
                          slotMatches))
                 | _ -> false)
            | _ -> false

        let callMatchesDescriptorBinding (callId: NodeId) (expectedBinding: string) =
            not (System.String.IsNullOrWhiteSpace expectedBinding) &&
            match boundary.Calls.TryFind callId with
            | Some call when call.Site = callId && revision.Nodes.ContainsKey callId ->
                match boundary.Imports.TryFind call.Import with
                | Some imp ->
                    importMatchesBinding imp expectedBinding &&
                    call.Result = imp.Result &&
                    (call.Arguments |> List.map (fun a -> a.Formal, a.Abi)) = imp.Parameters
                | None -> false
            | _ -> false

        let sharedBufferViewUseCheck (key: NodeId) (row: BoundarySharedBufferViewUse) =
            let declOpt = boundary.SharedBufferPlacements.TryFind row.PlacementDeclaration
            let elementOk =
                match declOpt, row.ElementSlot with
                | Some d, SettledSlot.InlineBytes(bytes, align) ->
                    bytes = d.Placement.MeasuredElementSize &&
                    align = d.Placement.LayoutAlignment &&
                    elementTypeMatchesStructLayout row.ElementType d.Placement.StructLayout
                | _ -> false
            let rec handleRootedInAcquisition (seen: Set<NodeId>) (id: NodeId) =
                if id = row.RegionAcquisitionCall then true
                elif Set.contains id seen then false
                else
                    let seen = Set.add id seen
                    let origin = exprOrigin Set.empty id
                    if origin = row.RegionAcquisitionCall then true
                    elif origin <> id && Set.contains origin seen then false
                    else
                        let seen = Set.add origin seen
                        match revision.Nodes.TryFind origin with
                        | Some { Kind = SemanticKind.Binding(_, isMutable, _, _); Children = init :: _ } when not isMutable ->
                            handleRootedInAcquisition seen init
                        | Some { Kind = SemanticKind.VarRef(_, Some target) } ->
                            match revision.Nodes.TryFind target with
                            | Some { Kind = SemanticKind.Binding(_, isMutable, _, _) } when isMutable -> false
                            | _ -> handleRootedInAcquisition seen target
                        | Some { Kind = SemanticKind.TypeAnnotation(expr, _) } ->
                            handleRootedInAcquisition seen expr
                        | _ -> false
            let rec originRootedInViewUse (seen: Set<NodeId>) (id: NodeId) =
                if handleRootedInAcquisition Set.empty id then true
                elif Set.contains id seen then false
                else
                    let seen = Set.add id seen
                    let origin = exprOrigin Set.empty id
                    if handleRootedInAcquisition Set.empty origin then true
                    elif origin <> id && Set.contains origin seen then false
                    else
                        let seen = Set.add origin seen
                        match revision.Nodes.TryFind origin with
                        | Some { Kind = SemanticKind.Binding(_, isMutable, _, _); Children = init :: _ } when not isMutable ->
                            originRootedInViewUse seen init
                        | Some { Kind = SemanticKind.VarRef(_, Some target) } ->
                            match revision.Nodes.TryFind target with
                            | Some { Kind = SemanticKind.Binding(_, isMutable, _, _) } when isMutable -> false
                            | _ -> originRootedInViewUse seen target
                        | Some { Kind = SemanticKind.TypeAnnotation(expr, _) } ->
                            originRootedInViewUse seen expr
                        | Some { Kind = SemanticKind.FieldGet(target, _) | SemanticKind.IndexGet(target, _) | SemanticKind.Deref target } ->
                            originRootedInViewUse seen target
                        | _ -> false
            let rec taintedCarrier (seen: Set<NodeId>) (id: NodeId) =
                if handleRootedInAcquisition Set.empty id then true
                elif Set.contains id seen then false
                else
                    let seen = Set.add id seen
                    match revision.Nodes.TryFind id with
                    | Some { Kind = SemanticKind.Binding(_, _, _, _); Children = init :: _ } ->
                        taintedCarrier seen init
                    | Some { Kind = SemanticKind.VarRef(_, Some target) } ->
                        taintedCarrier seen target
                    | Some { Kind = SemanticKind.IndexGet(target, _) | SemanticKind.Deref target
                                  | SemanticKind.TypeAnnotation(target, _) | SemanticKind.Upcast(target, _)
                                  | SemanticKind.Downcast(target, _) | SemanticKind.AddressOf(target, _)
                                  | SemanticKind.CellAddress target | SemanticKind.ElementAddress(target, _)
                                  | SemanticKind.FieldAddress(target, _) | SemanticKind.Reborrow target
                                  | SemanticKind.EagerExpr target | SemanticKind.TupleGet(target, _)
                                  | SemanticKind.DUEliminate(target, _, _, _) | SemanticKind.LazyForce target
                                  | SemanticKind.Lambda(_, target, _, _, _) | SemanticKind.LazyExpr(target, _)
                                  | SemanticKind.SeqExpr(target, _) } ->
                        taintedCarrier seen target
                    | Some { Kind = SemanticKind.Application(fn, _) } ->
                        taintedCarrier seen fn
                    | Some { Kind = SemanticKind.IfThenElse(_, thenB, elseB) } ->
                        taintedCarrier seen thenB || (elseB |> Option.exists (taintedCarrier seen))
                    | Some { Kind = SemanticKind.Match(_, cases) } ->
                        cases |> List.exists (fun c -> taintedCarrier seen c.Body)
                    | Some { Kind = SemanticKind.CaseElimination(_, arms) } ->
                        arms |> List.exists (fun a -> taintedCarrier seen a.Body)
                    | Some { Kind = SemanticKind.ContinuationDispatch(_, cases, other) } ->
                        taintedCarrier seen other || (cases |> List.exists (snd >> taintedCarrier seen))
                    | Some { Kind = SemanticKind.TryWith(body, handler) } ->
                        taintedCarrier seen body || taintedCarrier seen handler
                    | Some { Kind = SemanticKind.TryFinally(body, _) } ->
                        taintedCarrier seen body
                    | Some { Kind = SemanticKind.Sequential items } ->
                        List.tryLast items |> Option.exists (taintedCarrier seen)
                    | Some { Kind = SemanticKind.TupleExpr elems | SemanticKind.ArrayExpr elems | SemanticKind.ListExpr elems } ->
                        elems |> List.exists (taintedCarrier seen)
                    | Some { Kind = SemanticKind.RecordExpr(fields, copyFrom) } ->
                        (fields |> List.exists (snd >> taintedCarrier seen)) ||
                        (copyFrom |> Option.exists (taintedCarrier seen))
                    | Some { Kind = SemanticKind.UnionCase(_, _, payload) | SemanticKind.DUConstruct(_, _, payload, _) } ->
                        payload |> Option.exists (taintedCarrier seen)
                    | _ -> false
            let rec taintedByAcquisition (seen: Set<NodeId>) (id: NodeId) =
                if originRootedInViewUse Set.empty id || taintedCarrier Set.empty id then true
                elif Set.contains id seen then false
                else
                    let seen = Set.add id seen
                    match revision.Nodes.TryFind id with
                    | Some { Kind = SemanticKind.Binding(_, _, _, _); Children = init :: _ } ->
                        taintedByAcquisition seen init
                    | Some { Kind = SemanticKind.VarRef(_, Some target) } ->
                        taintedByAcquisition seen target
                    | Some { Kind = SemanticKind.FieldGet(target, _) | SemanticKind.IndexGet(target, _) | SemanticKind.Deref target
                                  | SemanticKind.TypeAnnotation(target, _) | SemanticKind.Upcast(target, _)
                                  | SemanticKind.Downcast(target, _) | SemanticKind.AddressOf(target, _)
                                  | SemanticKind.CellAddress target | SemanticKind.ElementAddress(target, _)
                                  | SemanticKind.FieldAddress(target, _) | SemanticKind.Reborrow target
                                  | SemanticKind.EagerExpr target | SemanticKind.TupleGet(target, _)
                                  | SemanticKind.DUEliminate(target, _, _, _) | SemanticKind.LazyForce target
                                  | SemanticKind.Lambda(_, target, _, _, _) | SemanticKind.LazyExpr(target, _)
                                  | SemanticKind.SeqExpr(target, _) } ->
                        taintedByAcquisition seen target
                    | _ -> false
            let kindChildren (kind: SemanticKind) : NodeId list =
                match kind with
                | SemanticKind.Application(fn, args) -> fn :: args
                | SemanticKind.Lambda(_, body, _, _, _) -> [ body ]
                | SemanticKind.Match(scrut, cases) ->
                    scrut :: (cases |> List.collect (fun c -> c.Body :: Option.toList c.Guard))
                | SemanticKind.CaseElimination(scrut, arms) ->
                    scrut :: (arms |> List.collect (fun a -> a.Body :: Option.toList a.Guard))
                | SemanticKind.Sequential items -> items
                | SemanticKind.WhileLoop(guard, body) -> [ guard; body ]
                | SemanticKind.ContinuationDispatch(sel, cases, other) ->
                    sel :: other :: (cases |> List.map snd)
                | SemanticKind.ForLoop(_, s, f, _, body) -> [ s; f; body ]
                | SemanticKind.ForEach(_, formal, coll, body) -> [ formal; coll; body ]
                | SemanticKind.IfThenElse(guard, thenB, elseB) -> [ guard; thenB ] @ Option.toList elseB
                | SemanticKind.Require(cond, _) -> [ cond ]
                | SemanticKind.TryWith(body, handler) -> [ body; handler ]
                | SemanticKind.TryFinally(body, cleanup) -> [ body; cleanup ]
                | SemanticKind.FieldGet(expr, _) | SemanticKind.Deref expr | SemanticKind.TypeAnnotation(expr, _)
                | SemanticKind.Upcast(expr, _) | SemanticKind.Downcast(expr, _) | SemanticKind.TypeTest(expr, _)
                | SemanticKind.AddressOf(expr, _) | SemanticKind.Reborrow expr | SemanticKind.EagerExpr expr -> [ expr ]
                | SemanticKind.FieldSet(expr, _, v) | SemanticKind.Set(expr, v) -> [ expr; v ]
                | SemanticKind.IndexGet(expr, idx) | SemanticKind.ElementAddress(expr, idx) -> [ expr; idx ]
                | SemanticKind.IndexSet(expr, idx, v) | SemanticKind.NamedIndexedPropertySet(expr, _, idx, v) -> [ expr; idx; v ]
                | SemanticKind.LazyExpr(body, _) | SemanticKind.SeqExpr(body, _) -> [ body ]
                | _ -> []
            let parentChildrenMap : Map<NodeId, NodeId list> =
                revision.Nodes
                |> Map.toList
                |> List.choose (fun (cid, cn) -> cn.Parent |> Option.map (fun pid -> pid, cid))
                |> List.groupBy fst
                |> List.map (fun (pid, pairs) -> pid, pairs |> List.map snd)
                |> Map.ofList
            let childrenByNode : Map<NodeId, NodeId list> =
                revision.Nodes
                |> Map.map (fun nid n ->
                    let fromParent = parentChildrenMap.TryFind nid |> Option.defaultValue []
                    List.distinct (n.Children @ kindChildren n.Kind @ fromParent))
            let rec subtreeContains (seen: Set<NodeId>) (rootId: NodeId) (targetId: NodeId) =
                if rootId = targetId then true
                elif Set.contains rootId seen then false
                else
                    let seen = Set.add rootId seen
                    let children = childrenByNode.TryFind rootId |> Option.defaultValue []
                    children |> List.exists (fun c -> subtreeContains seen c targetId)
            let callsAndProjectionsOk =
                match declOpt with
                | None -> false
                | Some d ->
                    let acqCallResultOk =
                        match boundary.Calls.TryFind row.RegionAcquisitionCall with
                        | Some call ->
                            match call.Result with
                            | Some(BoundaryScalar.Integer(bits, false)) when bits > 0 -> true
                            | Some(BoundaryScalar.ResourceHandle _) -> true
                            | _ -> false
                        | None -> false
                    let regionConsumerCallOk (callId: NodeId) (expectedBinding: string) =
                        callMatchesDescriptorBinding callId expectedBinding &&
                        match boundary.Calls.TryFind callId with
                        | Some call ->
                            not call.Arguments.IsEmpty &&
                            (call.Arguments |> List.exists (fun arg -> handleRootedInAcquisition Set.empty arg.Actual)) &&
                            (match call.Result with
                             | None | Some(BoundaryScalar.Integer _) -> true
                             | _ -> false)
                        | None -> false
                    let acqOk =
                        callMatchesDescriptorBinding row.RegionAcquisitionCall d.RegionDescriptor.Acquire &&
                        acqCallResultOk
                    let relOk =
                        if d.Placement.LeakedAtExit then
                            row.RegionReleaseCall.IsNone && row.ReleaseOrder.IsNone
                        else
                            match row.RegionReleaseCall, row.ReleaseOrder, d.RegionDescriptor.Release with
                            | Some relCallId, Some relOrd, Some relBinding ->
                                row.AcquisitionOrder < relOrd &&
                                regionConsumerCallOk relCallId relBinding
                            | _ -> false
                    let syncOk =
                        row.SyncCalls.Length = row.SyncOrders.Length &&
                        (row.SyncCalls |> List.forall (fun syncId ->
                            d.RegionDescriptor.Sync
                            |> Array.exists (fun syncBinding -> regionConsumerCallOk syncId syncBinding)))
                    let foreignUsesOk =
                        row.ForeignUseCalls.Length = row.ForeignUseOrders.Length &&
                        (row.ForeignUseCalls |> List.forall (fun fCallId ->
                            d.RegionDescriptor.ForeignUses
                            |> Array.exists (fun fuBinding -> regionConsumerCallOk fCallId fuBinding)))
                    let isReadProjectionNode (nodeId: NodeId) =
                        not (boundary.Calls.ContainsKey nodeId) &&
                        match revision.Nodes.TryFind nodeId with
                        | Some { Kind = SemanticKind.FieldGet(target, fieldName) } ->
                            originRootedInViewUse Set.empty target &&
                            (d.Placement.StructLayout.Layout.Fields
                             |> Array.exists (fun f -> f.Name = fieldName && f.Access <> BAREWire.Hardware.AccessKind.WriteOnly))
                        | Some { Kind = SemanticKind.IndexGet(target, _) | SemanticKind.Deref target } ->
                            originRootedInViewUse Set.empty target &&
                            (d.Placement.StructLayout.Layout.Fields
                             |> Array.forall (fun f -> f.Access <> BAREWire.Hardware.AccessKind.WriteOnly))
                        | Some { Kind = SemanticKind.VarRef(_, Some target) } ->
                            originRootedInViewUse Set.empty target &&
                            (d.Placement.StructLayout.Layout.Fields
                             |> Array.forall (fun f -> f.Access <> BAREWire.Hardware.AccessKind.WriteOnly))
                        | _ -> false
                    let isWriteProjectionNode (nodeId: NodeId) =
                        not (boundary.Calls.ContainsKey nodeId) &&
                        match revision.Nodes.TryFind nodeId with
                        | Some { Kind = SemanticKind.FieldSet(target, fieldName, _) } ->
                            originRootedInViewUse Set.empty target &&
                            (d.Placement.StructLayout.Layout.Fields
                             |> Array.exists (fun f -> f.Name = fieldName && f.Access <> BAREWire.Hardware.AccessKind.ReadOnly))
                        | Some { Kind = SemanticKind.IndexSet(target, _, _) } ->
                            originRootedInViewUse Set.empty target &&
                            (d.Placement.StructLayout.Layout.Fields
                             |> Array.forall (fun f -> f.Access <> BAREWire.Hardware.AccessKind.ReadOnly))
                        | _ -> false
                    let isSubViewTargetOfListedProjection (candidateId: NodeId) =
                        (row.ViewProjections @ row.WriteProjections)
                        |> List.exists (fun projId ->
                            projId <> candidateId &&
                            match revision.Nodes.TryFind projId with
                            | Some { Kind = SemanticKind.FieldGet(t, _) | SemanticKind.IndexGet(t, _) | SemanticKind.Deref t
                                          | SemanticKind.FieldSet(t, _, _) | SemanticKind.IndexSet(t, _, _) } ->
                                t = candidateId ||
                                (match revision.Nodes.TryFind t with
                                 | Some { Kind = SemanticKind.VarRef(_, Some bId) } ->
                                     match revision.Nodes.TryFind bId with
                                     | Some { Kind = SemanticKind.Binding(_, false, _, _); Children = init :: _ } -> init = candidateId
                                     | _ -> false
                                 | _ -> false)
                            | _ -> false)
                    let noUnauthorizedHandleOrViewConsumers =
                        revision.Nodes
                        |> Map.forall (fun nodeId node ->
                            match node.Kind with
                            | SemanticKind.FieldSet(_, _, value) ->
                                not (taintedCarrier Set.empty value)
                            | SemanticKind.IndexSet(_, index, value) ->
                                not (taintedCarrier Set.empty index) &&
                                not (taintedCarrier Set.empty value)
                            | SemanticKind.IndexGet(_, index) ->
                                not (taintedCarrier Set.empty index)
                            | SemanticKind.NamedIndexedPropertySet(target, _, index, value) ->
                                not (taintedByAcquisition Set.empty target) &&
                                not (taintedCarrier Set.empty index) &&
                                not (taintedCarrier Set.empty value)
                            | SemanticKind.Set(target, value) ->
                                not (taintedByAcquisition Set.empty target) &&
                                not (taintedCarrier Set.empty value)
                            | SemanticKind.Binding(_, isMutable, _, _) when isMutable ->
                                not (node.Children |> List.exists (taintedCarrier Set.empty))
                            | SemanticKind.Upcast(expr, _) | SemanticKind.Downcast(expr, _)
                            | SemanticKind.TypeTest(expr, _) | SemanticKind.AddressOf(expr, _)
                            | SemanticKind.CellAddress expr | SemanticKind.ElementAddress(expr, _)
                            | SemanticKind.FieldAddress(expr, _) | SemanticKind.Reborrow expr
                            | SemanticKind.TupleGet(expr, _) | SemanticKind.DUEliminate(expr, _, _, _)
                            | SemanticKind.Yield expr | SemanticKind.YieldBang expr
                            | SemanticKind.LazyForce expr | SemanticKind.EagerExpr expr
                            | SemanticKind.TraitCall(_, _, expr) ->
                                not (taintedCarrier Set.empty expr)
                            | SemanticKind.FrameWrite(_, _, value) | SemanticKind.EnvironmentWrite(_, _, value)
                            | SemanticKind.LazyWrite(_, _, value) ->
                                not (taintedCarrier Set.empty value)
                            | SemanticKind.EnvironmentCreate(_, inits) | SemanticKind.LazyEnvironment(_, inits) ->
                                not (inits |> List.exists (snd >> taintedCarrier Set.empty))
                            | SemanticKind.IfThenElse(guard, thenB, elseB) ->
                                not (taintedCarrier Set.empty guard) &&
                                not (taintedCarrier Set.empty thenB) &&
                                not (elseB |> Option.exists (taintedCarrier Set.empty))
                            | SemanticKind.Match(scrut, cases) ->
                                not (taintedCarrier Set.empty scrut) &&
                                not (cases |> List.exists (fun c ->
                                    taintedCarrier Set.empty c.Body ||
                                    (c.Guard |> Option.exists (taintedCarrier Set.empty))))
                            | SemanticKind.CaseElimination(scrut, arms) ->
                                not (taintedCarrier Set.empty scrut) &&
                                not (arms |> List.exists (fun a ->
                                    taintedCarrier Set.empty a.Body ||
                                    (a.Guard |> Option.exists (taintedCarrier Set.empty))))
                            | SemanticKind.ContinuationDispatch(sel, cases, other) ->
                                not (taintedCarrier Set.empty sel) &&
                                not (taintedCarrier Set.empty other) &&
                                not (cases |> List.exists (snd >> taintedCarrier Set.empty))
                            | SemanticKind.TryWith(body, handler) ->
                                not (taintedCarrier Set.empty body) &&
                                not (taintedCarrier Set.empty handler)
                            | SemanticKind.TryFinally(body, cleanup) ->
                                not (taintedCarrier Set.empty body) &&
                                not (taintedCarrier Set.empty cleanup)
                            | SemanticKind.Lambda(_, body, _, _, _) | SemanticKind.LazyExpr(body, _)
                            | SemanticKind.SeqExpr(body, _) ->
                                not (taintedCarrier Set.empty body)
                            | SemanticKind.TupleExpr elems | SemanticKind.ArrayExpr elems | SemanticKind.ListExpr elems ->
                                not (elems |> List.exists (taintedCarrier Set.empty))
                            | SemanticKind.RecordExpr(fields, copyFrom) ->
                                not (fields |> List.exists (snd >> taintedCarrier Set.empty)) &&
                                not (copyFrom |> Option.exists (taintedCarrier Set.empty))
                            | SemanticKind.UnionCase(_, _, payload) | SemanticKind.DUConstruct(_, _, payload, _)
                            | SemanticKind.DUInitialize(_, _, _, payload) ->
                                not (payload |> Option.exists (taintedCarrier Set.empty))
                            | SemanticKind.Application(fn, args) ->
                                not (taintedCarrier Set.empty fn) &&
                                (if args |> List.exists (taintedCarrier Set.empty) then
                                     row.RegionReleaseCall = Some nodeId ||
                                     List.contains nodeId row.SyncCalls ||
                                     List.contains nodeId row.ForeignUseCalls
                                 else true)
                            | _ -> true)
                    let allGraphWritesListed =
                        revision.Nodes
                        |> Map.forall (fun nodeId node ->
                            match node.Kind with
                            | SemanticKind.FieldSet(target, _, _) | SemanticKind.IndexSet(target, _, _)
                                when originRootedInViewUse Set.empty target || taintedByAcquisition Set.empty target ->
                                originRootedInViewUse Set.empty target &&
                                List.contains nodeId row.WriteProjections
                            | _ -> true)
                    let allGraphReadsListed =
                        revision.Nodes
                        |> Map.forall (fun nodeId node ->
                            match node.Kind with
                            | SemanticKind.FieldGet(target, _)
                                when originRootedInViewUse Set.empty target || taintedByAcquisition Set.empty target ->
                                originRootedInViewUse Set.empty target &&
                                List.contains nodeId row.ViewProjections
                            | SemanticKind.IndexGet(target, _) | SemanticKind.Deref target
                                when originRootedInViewUse Set.empty target || taintedByAcquisition Set.empty target ->
                                originRootedInViewUse Set.empty target &&
                                (List.contains nodeId row.ViewProjections || isSubViewTargetOfListedProjection nodeId)
                            | _ -> true)
                    let allGraphRegionCallsListed =
                        boundary.Calls
                        |> Map.forall (fun callId call ->
                            if callId = row.RegionAcquisitionCall then true
                            elif call.Arguments |> List.exists (fun arg -> handleRootedInAcquisition Set.empty arg.Actual || taintedCarrier Set.empty arg.Actual) then
                                let isRel =
                                    match d.RegionDescriptor.Release with
                                    | Some relB -> callMatchesDescriptorBinding callId relB && row.RegionReleaseCall = Some callId
                                    | None -> false
                                let isSync =
                                    d.RegionDescriptor.Sync |> Array.exists (callMatchesDescriptorBinding callId) &&
                                    List.contains callId row.SyncCalls
                                let isFu =
                                    d.RegionDescriptor.ForeignUses |> Array.exists (callMatchesDescriptorBinding callId) &&
                                    List.contains callId row.ForeignUseCalls
                                isRel || isSync || isFu
                            else true)
                    let isReadOnlyPlacement =
                        d.Placement.SpaceDescriptor.Access = "ReadOnly" ||
                        d.Placement.ViewLayout.Access = BAREWire.Hardware.AccessKind.ReadOnly ||
                        d.Space.Access = BAREWire.Platform.Access.ReadOnly
                    let isWriteOnlyPlacement =
                        d.Placement.SpaceDescriptor.Access = "WriteOnly" ||
                        d.Placement.ViewLayout.Access = BAREWire.Hardware.AccessKind.WriteOnly ||
                        d.Space.Access = BAREWire.Platform.Access.WriteOnly
                    let projectionsOk =
                        not (row.ViewProjections.IsEmpty && row.WriteProjections.IsEmpty && row.ForeignUseCalls.IsEmpty) &&
                        row.ViewProjections.Length = row.ProjectionOrders.Length &&
                        row.WriteProjections.Length = row.WriteProjectionOrders.Length &&
                        noUnauthorizedHandleOrViewConsumers &&
                        allGraphWritesListed &&
                        allGraphReadsListed &&
                        allGraphRegionCallsListed &&
                        (if isWriteOnlyPlacement then
                             row.ViewProjections.IsEmpty && row.ProjectionOrders.IsEmpty
                         else
                             row.ViewProjections |> List.forall isReadProjectionNode) &&
                        (if isReadOnlyPlacement then
                             row.WriteProjections.IsEmpty && row.WriteProjectionOrders.IsEmpty
                         else
                             row.WriteProjections |> List.forall isWriteProjectionNode)
                    let allRoleNodes =
                        row.RegionAcquisitionCall
                        :: (Option.toList row.RegionReleaseCall)
                        @ row.SyncCalls
                        @ row.ForeignUseCalls
                        @ row.ViewProjections
                        @ row.WriteProjections
                    let rolesDistinct =
                        (List.distinct allRoleNodes).Length = allRoleNodes.Length &&
                        List.contains row.Site (row.ViewProjections @ row.WriteProjections @ row.ForeignUseCalls)
                    let allRoleOrders =
                        row.AcquisitionOrder
                        :: (Option.toList row.ReleaseOrder)
                        @ row.SyncOrders
                        @ row.ForeignUseOrders
                        @ row.ProjectionOrders
                        @ row.WriteProjectionOrders
                    let allUseOrders =
                        row.SyncOrders @ row.ForeignUseOrders @ row.ProjectionOrders @ row.WriteProjectionOrders
                    let clefAccessOrders =
                        row.ProjectionOrders @ row.WriteProjectionOrders
                    let isEntryPointLambda (n: SemanticNode) =
                        revision.Codata.DeclarationRootLambdas.TryFind n.Id = Some DeclRoot.EntryPoint ||
                        List.contains (n.Id, DeclRoot.EntryPoint) revision.DeclarationRoots ||
                        (n.Parent |> Option.exists (fun pid ->
                            List.contains (pid, DeclRoot.EntryPoint) revision.DeclarationRoots ||
                            match revision.Nodes.TryFind pid with
                            | Some { Kind = SemanticKind.Binding(_, _, _, Some DeclRoot.EntryPoint) } -> true
                            | _ -> false))
                    let controlFlowSubScopes : (bool * bool * NodeId) list =
                        revision.Nodes.Values
                        |> Seq.toList
                        |> List.collect (fun n ->
                            match n.Kind with
                            | SemanticKind.WhileLoop(guard, body) -> [ (true, false, guard); (true, false, body) ]
                            | SemanticKind.ForLoop(_, s, f, _, body) -> [ (false, false, s); (false, false, f); (true, false, body) ]
                            | SemanticKind.ForEach(_, _, coll, body) -> [ (false, false, coll); (true, false, body) ]
                            | SemanticKind.IfThenElse(_, thenB, elseB) ->
                                (false, false, thenB) :: (elseB |> Option.map (fun e -> (false, false, e)) |> Option.toList)
                            | SemanticKind.Match(_, cases) ->
                                cases |> List.collect (fun c -> (false, false, c.Body) :: (c.Guard |> Option.map (fun g -> (false, false, g)) |> Option.toList))
                            | SemanticKind.CaseElimination(_, arms) ->
                                arms |> List.collect (fun a -> (false, false, a.Body) :: (a.Guard |> Option.map (fun g -> (false, false, g)) |> Option.toList))
                            | SemanticKind.ContinuationDispatch(_, cases, other) ->
                                (false, false, other) :: (cases |> List.map (fun (_, b) -> (false, false, b)))
                            | SemanticKind.TryWith(body, handler) -> [ (false, false, body); (false, false, handler) ]
                            | SemanticKind.TryFinally(body, cleanup) -> [ (false, false, body); (false, false, cleanup) ]
                            | SemanticKind.Lambda(_, body, _, _, _) ->
                                [ (not (isEntryPointLambda n), true, body) ]
                            | SemanticKind.LazyExpr(body, _) | SemanticKind.SeqExpr(body, _) ->
                                [ (true, true, body) ]
                            | _ -> [])
                    let controlFlowScopesConsistent =
                        controlFlowSubScopes
                        |> List.forall (fun (isLoop, isDeferred, scopeRoot) ->
                            let acqInScope = subtreeContains Set.empty scopeRoot row.RegionAcquisitionCall
                            if acqInScope then
                                (allRoleNodes |> List.forall (subtreeContains Set.empty scopeRoot)) &&
                                (not isLoop || row.RegionReleaseCall.IsSome)
                            elif isDeferred then
                                allRoleNodes |> List.forall (fun rn -> not (subtreeContains Set.empty scopeRoot rn))
                            else
                                match row.RegionReleaseCall with
                                | Some relId -> not (subtreeContains Set.empty scopeRoot relId)
                                | None -> true)
                    let syncPairs =
                        if row.SyncCalls.Length = row.SyncOrders.Length then List.zip row.SyncCalls row.SyncOrders else []
                    let foreignUsePairs =
                        if row.ForeignUseCalls.Length = row.ForeignUseOrders.Length then List.zip row.ForeignUseCalls row.ForeignUseOrders else []
                    let clefAccessPairs =
                        (if row.ViewProjections.Length = row.ProjectionOrders.Length then List.zip row.ViewProjections row.ProjectionOrders else [])
                        @ (if row.WriteProjections.Length = row.WriteProjectionOrders.Length then List.zip row.WriteProjections row.WriteProjectionOrders else [])
                    let foreignUsesBracketed =
                        if row.ForeignUseOrders.IsEmpty || clefAccessOrders.IsEmpty then true
                        elif isReadOnlyPlacement && row.SyncOrders.IsEmpty then true
                        else
                            not syncPairs.IsEmpty &&
                            (foreignUsePairs |> List.forall (fun (fId, fOrd) ->
                                clefAccessPairs |> List.forall (fun (pId, pOrd) ->
                                    syncPairs |> List.exists (fun (sId, sOrd) ->
                                        let orderBetween = (fOrd < sOrd && sOrd < pOrd) || (pOrd < sOrd && sOrd < fOrd)
                                        let syncScopeCoversPair =
                                            controlFlowSubScopes
                                            |> List.forall (fun (_, _, scopeRoot) ->
                                                if subtreeContains Set.empty scopeRoot sId then
                                                    subtreeContains Set.empty scopeRoot fId &&
                                                    subtreeContains Set.empty scopeRoot pId
                                                else true)
                                        orderBetween && syncScopeCoversPair))))
                    let nodeOrderPairs =
                        [ (row.RegionAcquisitionCall, row.AcquisitionOrder) ]
                        @ (match row.RegionReleaseCall, row.ReleaseOrder with Some c, Some o -> [ (c, o) ] | _ -> [])
                        @ syncPairs
                        @ foreignUsePairs
                        @ clefAccessPairs
                    let sequentialOrdersConsistent =
                        revision.Nodes.Values
                        |> Seq.forall (fun n ->
                            match n.Kind with
                            | SemanticKind.Sequential items when items.Length >= 2 ->
                                [ for i in 0 .. items.Length - 2 do
                                      for j in i + 1 .. items.Length - 1 do
                                          let itemI = items[i]
                                          let itemJ = items[j]
                                          for (nodeA, ordA) in nodeOrderPairs do
                                              for (nodeB, ordB) in nodeOrderPairs do
                                                  if nodeA <> nodeB &&
                                                     subtreeContains Set.empty itemI nodeA &&
                                                     not (subtreeContains Set.empty itemJ nodeA) &&
                                                     subtreeContains Set.empty itemJ nodeB &&
                                                     not (subtreeContains Set.empty itemI nodeB) then
                                                      yield ordA < ordB ]
                                |> List.forall id
                            | _ -> true)
                    let ordersDominate =
                        row.AcquisitionOrder >= 0 &&
                        (List.distinct allRoleOrders).Length = allRoleOrders.Length &&
                        (allUseOrders |> List.forall (fun ord ->
                            row.AcquisitionOrder < ord &&
                            (match row.ReleaseOrder with
                             | Some relOrd -> ord < relOrd
                             | None -> true))) &&
                        controlFlowScopesConsistent &&
                        foreignUsesBracketed &&
                        sequentialOrdersConsistent
                    acqOk && relOk && syncOk && foreignUsesOk && projectionsOk && rolesDistinct && ordersDominate
            let accountOk =
                key = row.Site &&
                revision.Nodes.ContainsKey row.Site &&
                revision.Nodes.ContainsKey row.RegionAcquisitionCall &&
                (row.RegionReleaseCall |> Option.forall revision.Nodes.ContainsKey) &&
                (row.SyncCalls |> List.forall revision.Nodes.ContainsKey) &&
                (row.ForeignUseCalls |> List.forall revision.Nodes.ContainsKey) &&
                (row.ViewProjections |> List.forall revision.Nodes.ContainsKey) &&
                (row.WriteProjections |> List.forall revision.Nodes.ContainsKey) &&
                (declOpt |> Option.exists (fun d -> d.Identity = row.PlacementDeclaration)) &&
                elementOk &&
                callsAndProjectionsOk
            let copiesOk = row.Copies = 0
            let spaceExtentObOpt =
                match declOpt with
                | Some decl when List.contains row.SpaceExtentObligation decl.Obligations ->
                    match revision.CurrentClaims.TryFind row.SpaceExtentObligation with
                    | Some info when List.contains info revision.Obligations ->
                        match info.Body with
                        | ObligationBody.SharedBufferPlacementObligation ob
                            when info.Id = ob.Id && info.Kind = ob.Kind && info.Logic = ob.Logic ->
                            Some ob
                        | _ -> None
                    | _ -> None
                | _ -> None
            let claimMatches (claimId: NodeId) (expectedFindingKind: string) (expectedFormKind: string) =
                match declOpt, revision.CurrentClaims.TryFind claimId with
                | Some decl, Some info when List.contains info revision.Obligations && List.contains claimId decl.Obligations ->
                    match info.Body with
                    | ObligationBody.SharedBufferPlacementObligation ob
                        when info.Id = ob.Id && info.Kind = ob.Kind && info.Logic = ob.Logic ->
                        sharedBufferObligationFormMatches decl spaceExtentObOpt ob expectedFindingKind expectedFormKind
                    | _ -> false
                | _ -> false
            let viewClaimsAlignedWithUse =
                match declOpt, revision.CurrentClaims.TryFind row.LifetimeObligation, revision.CurrentClaims.TryFind row.ExclusivityObligation with
                | Some d,
                  Some { Body = ObligationBody.SharedBufferPlacementObligation lifeOb },
                  Some { Body = ObligationBody.SharedBufferPlacementObligation exclOb } ->
                    let isReadOnlyPlacement =
                        d.Placement.SpaceDescriptor.Access = "ReadOnly" ||
                        d.Placement.ViewLayout.Access = BAREWire.Hardware.AccessKind.ReadOnly ||
                        d.Space.Access = BAREWire.Platform.Access.ReadOnly
                    lifeOb.Form.Values.Length = 8 &&
                    (lifeOb.Form.Values[7] = 1L) = row.ReleaseOrder.IsNone &&
                    exclOb.Form.Values.Length = 7 + d.Placement.StructLayout.Layout.Fields.Length &&
                    (exclOb.Form.Values[0] = 1L) = isReadOnlyPlacement &&
                    not (exclOb.Form.Values[0] = 1L && not row.WriteProjections.IsEmpty)
                | _ -> false
            let obligationsOk =
                claimMatches row.LayoutObligation BAREWire.Platform.FindingKind.SharedBufferLayoutInvalid BAREWire.Platform.FormKind.SharedBufferLayout &&
                claimMatches row.ExtentObligation BAREWire.Platform.FindingKind.SharedBufferExtentInvalid BAREWire.Platform.FormKind.SharedBufferExtent &&
                claimMatches row.LifetimeObligation BAREWire.Platform.FindingKind.SharedBufferLifetimeInvalid BAREWire.Platform.FormKind.SharedBufferLifetime &&
                claimMatches row.ExclusivityObligation BAREWire.Platform.FindingKind.SharedBufferConflictingAccess BAREWire.Platform.FormKind.SharedBufferExclusivity &&
                claimMatches row.SpaceExtentObligation BAREWire.Platform.FindingKind.SharedBufferExtentInvalid BAREWire.Platform.FormKind.SharedBufferSpaceExtent &&
                viewClaimsAlignedWithUse
            let requiredUseNodes =
                row.Site
                :: row.PlacementDeclaration
                :: row.RegionAcquisitionCall
                :: (Option.toList row.RegionReleaseCall)
                @ row.SyncCalls
                @ row.ForeignUseCalls
                @ row.ViewProjections
                @ row.WriteProjections
                @ [ row.ExtentObligation
                    row.LayoutObligation
                    row.LifetimeObligation
                    row.ExclusivityObligation
                    row.SpaceExtentObligation ]
            let participantsOk =
                match row.Participants with
                | ParticipantEvidence.Established ps ->
                    not ps.IsEmpty &&
                    (requiredUseNodes |> List.forall (fun n -> ps |> List.exists (fun part -> part.Node = n)))
                | ParticipantEvidence.Pending _ -> false
            [ if not accountOk then
                  yield defect "Emission.Boundary.SharedBufferViewUses.Account" key "The shared-buffer view use differs from its site, placement declaration, region acquisition/release calls, or view projections."
              if not copiesOk then
                  yield defect "Emission.Boundary.SharedBufferViewUses.Copies" key "A zero-copy shared-buffer view use requires Copies = 0."
              if not obligationsOk then
                  yield defect "Emission.Boundary.SharedBufferViewUses.Obligations" key "The shared-buffer view use lacks matching FS9220-FS9223 SharedBufferPlacementObligation claims in CurrentClaims."
              if not participantsOk then
                  yield defect "Emission.Boundary.SharedBufferViewUses.Participants" key "The shared-buffer view use lacks established participant evidence." ]

        // Passive replay of resource evidence. A well-formed claim may still
        // be refuted; this reader checks its source correspondence, not safety.
        let resourceClaim kind citizen =
            revision.CurrentClaims.TryFind citizen
            |> Option.filter (fun info -> info.Kind = kind && List.contains info revision.Obligations)
        let conversionAt citizen =
            resourceClaim "foreign-resource-nullable-conversion" citizen
            |> Option.bind (fun info -> match info.Body with ObligationBody.ResourceConversion model -> Some model | _ -> None)
        let cleanupAt citizen =
            resourceClaim "foreign-resource-cleanup" citizen
            |> Option.bind (fun info -> match info.Body with ObligationBody.ResourceCleanup model -> Some model | _ -> None)
        let evaluationFor (owners: Set<NodeId>) =
            boundary.ResourceEvidence |> Option.toList |> List.collect (fun evidence ->
                evidence.Relations |> List.filter (fun row -> row.Sources |> List.tryHead |> Option.exists owners.Contains))
        let supportAt site citizen (resource: BoundaryResourceDeclaration) (cleanup: ResourceCleanupModel) =
            let required =
                Set.union resource.Participants
                    (cleanup.Relations |> List.collect (fun row -> row.Target :: row.Sources) |> Set.ofList)
            match revision.ObligationSources.TryFind citizen with
            | Some [sources] -> List.tryHead sources = Some site && Set.isSubset required (Set.ofList sources)
            | _ -> false
        let casesCurrent (cleanup: ResourceCleanupModel) =
            let sites = cleanup.Relations |> List.map _.Target |> List.distinct
            let expected =
                sites |> List.choose (fun site ->
                    match revision.Nodes.TryFind site with
                    | Some { Kind = SemanticKind.CaseElimination(subject, arms) } ->
                        Some { Site = site; Subject = subject
                               Domain = [cleanup.ConversionModel.NoneCase; cleanup.ConversionModel.SomeCase]
                               Arms = arms |> List.map (fun arm ->
                                   { Ordinal = match arm.Pattern with Pattern.Union(_, ordinal, _, _) -> Some ordinal | _ -> None
                                     Body = arm.Body
                                     BooleanResult = match revision.Nodes.TryFind arm.Body with
                                                     | Some { Kind = SemanticKind.Literal(NativeLiteral.Bool value) } -> Some value
                                                     | _ -> None }) }
                    | _ -> None)
            let literals = sites |> List.choose (fun site ->
                match revision.Nodes.TryFind site with
                | Some { Kind = SemanticKind.Literal(NativeLiteral.Bool value) } -> Some(site, value)
                | _ -> None)
            List.sort expected = List.sort cleanup.Cases && List.sort literals = List.sort cleanup.LiteralGuards
        let representationCurrent (call: BoundaryCall) (account: BoundaryResourceAcquisition) (model: ResourceConversionModel) =
            match account.Tag, revision.Emission.Numeric.OccurrenceRepresentations.TryFind call.Site, revision.Platform.Pointer with
            | SettledSlot.Integer(tagBits, _),
              Some(Ok(ValueRepresentation.Union([("None", []); ("Some", [ValueRepresentation.Scalar(SettledSlot.CHandle(handle, bits, alignment))])], Some(offset, bytes, optionAlignment)))),
              Ok selectedBits ->
                model.HandleType = handle && model.PointerBits = bits && model.SelectedPointerBits = selectedBits
                && model.HandleBytes = bits / 8 && model.HandleAlignment = alignment
                && model.PayloadOffset = offset && model.OptionBytes = bytes && model.OptionAlignment = optionAlignment
                && model.TagBits = tagBits && model.TagBytes = tagBits / 8
                && account.NoneCase = model.NoneCase && account.SomeCase = model.SomeCase
                && model.CaseCount = 2
                && model.Arms =
                    [ { NativeNonNull = false; CaseOrdinal = account.NoneCase; PayloadOrigin = None }
                      { NativeNonNull = true; CaseOrdinal = account.SomeCase; PayloadOrigin = Some call.Site } ]
            | _ -> false
        let callIncidence (call: BoundaryCall) =
            match revision.Nodes.TryFind call.Site, boundary.Imports.TryFind call.Import with
            | Some { Kind = SemanticKind.Application(callee, actuals); Children = children }, Some imported ->
                call.Entry.IsNone && callee = call.Callee && children = callee :: actuals
                && actuals = (call.Arguments |> List.map _.Actual) @ call.ErasedUnitArguments
                && (call.Arguments |> List.map (fun operand -> operand.Formal, operand.Abi)) = imported.Parameters
                && call.Result = imported.Result
            | _ -> false
        let resourceCall (call: BoundaryCall) =
            match call.Resource with
            | Some(BoundaryResourceUse.AcquireNullable account) ->
                match boundary.ResourceDeclarations.TryFind account.Declaration,
                      boundary.Imports.TryFind call.Import, conversionAt account.Conversion, cleanupAt account.Cleanup with
                | Some resource, Some imported, Some conversion, Some cleanup ->
                    callIncidence call && imported.Binding = resource.Acquisition
                    && call.Result = Some(BoundaryScalar.ResourceHandle(resource.Identity, true))
                    && conversion.Acquisition = call.Site && conversion.Declaration = resource.Identity && conversion.Import = call.Import
                    && conversion.OptionType = resource.ResultType && conversion.HandleType = resource.HandleType
                    && conversion.PointerBits = resource.PointerBits && representationCurrent call account conversion
                    && (boundary.ResourceEvidence |> Option.exists (fun evidence ->
                        conversion.Core = evidence.Core && evidence.Premises.ContainsKey evidence.Core && evidence.Premises.ContainsKey evidence.Platform))
                    && cleanup.Acquisition = call.Site && cleanup.Declaration = resource.Identity && cleanup.Release = resource.Release
                    && cleanup.Conversion = account.Conversion && cleanup.ConversionModel = conversion
                    && (match cleanup.Relations |> List.filter (fun row -> row.Role = ResourceEvaluationRole.Root) with
                        | [{ Sources = [owner; _] }] ->
                            List.sort cleanup.Relations = List.sort (evaluationFor (Set.singleton owner))
                        | _ -> false)
                    && casesCurrent cleanup
                    && supportAt call.Site account.Conversion resource cleanup && supportAt call.Site account.Cleanup resource cleanup
                | _ -> false
            | Some(BoundaryResourceUse.ReleaseOwned account) ->
                match cleanupAt account.Cleanup, boundary.Calls.TryFind account.Acquisition, boundary.Imports.TryFind call.Import with
                | Some cleanup, Some acquisition, Some imported ->
                    callIncidence call && cleanup.Acquisition = account.Acquisition && cleanup.Declaration = account.Declaration
                    && (match acquisition.Resource with
                        | Some(BoundaryResourceUse.AcquireNullable original) -> original.Declaration = account.Declaration && original.Cleanup = account.Cleanup
                        | _ -> false)
                    && (cleanup.Points |> List.exists (fun point ->
                        point.Site = call.Site && point.Port = EvaluationPort.Exit
                        && (match point.Event, call.Arguments with
                            | Some(ResourceFlowEvent.Release(actual, binding)), [operand] -> actual = operand.Actual && binding = imported.Binding
                            | _ -> false)))
                | _ -> false
            | None ->
                not (call.Result |> Option.exists (function BoundaryScalar.ResourceHandle _ -> true | _ -> false)) &&
                (call.Arguments |> List.forall (fun arg ->
                    match arg.Abi with
                    | BoundaryScalar.ResourceHandle(decl, nullable) ->
                        boundary.ResourceDeclarations.ContainsKey decl ||
                        (decl = arg.Formal &&
                         (boundary.Imports.TryFind call.Import
                          |> Option.exists (fun imp ->
                              isBorrowedCHandleFormal imp decl nullable ||
                              (not nullable &&
                               imp.DeclarationFacts.ContainsKey decl &&
                               (imp.SourceTypes.TryFind decl
                                |> Option.exists (fun ty ->
                                    boundary.SharedBufferViewUses.Values
                                    |> Seq.exists (fun vu ->
                                        (vu.RegionReleaseCall = Some call.Site ||
                                         List.contains call.Site vu.SyncCalls ||
                                         List.contains call.Site vu.ForeignUseCalls) &&
                                        vu.ElementType = ty &&
                                        (boundary.SharedBufferPlacements.TryFind vu.PlacementDeclaration
                                         |> Option.exists (fun sp -> elementTypeMatchesStructLayout ty sp.Placement.StructLayout)))))))))
                    | _ -> true))
        let resourceAccess key (access: BoundaryResourceAccess) =
            match cleanupAt access.Cleanup, boundary.ResourceDeclarations.TryFind access.Declaration,
                  boundary.Calls.TryFind access.Acquisition, revision.Nodes.TryFind access.Site, revision.Nodes.TryFind access.Source with
            | Some cleanup, Some resource, Some acquisition, Some node, Some source ->
                let incidence, expectedEvent =
                    match access.Kind, node.Kind, node.Children with
                    | BoundaryResourceAccessKind.OptionTag, SemanticKind.CaseElimination(subject, _), _
                    | BoundaryResourceAccessKind.OptionTag, SemanticKind.DUGetTag(subject, _), _ ->
                        subject = access.Source && source.Type = resource.ResultType, None
                    | BoundaryResourceAccessKind.OptionPayload, SemanticKind.DUEliminate(subject, ordinal, "Some", _), _ ->
                        subject = access.Source && ordinal = cleanup.ConversionModel.SomeCase
                        && source.Type = resource.ResultType && node.Type = resource.HandleType, Some(ResourceFlowEvent.Payload access.Source)
                    | BoundaryResourceAccessKind.ImmutableAlias, _, _ ->
                        let original =
                            match node.Kind, node.Children with
                            | SemanticKind.VarRef(_, Some binding), _ -> Some binding
                            | SemanticKind.Binding(_, false, false, _), [initializer] -> Some initializer
                            | SemanticKind.TypeAnnotation(inner, _), [actual] when inner = actual -> Some inner
                            | _ -> None
                        let event =
                            if node.Type = resource.ResultType then Some(ResourceFlowEvent.OptionAlias access.Source)
                            elif node.Type = resource.HandleType then Some(ResourceFlowEvent.HandleAlias access.Source)
                            else None
                        original = Some access.Source && node.Type = source.Type && event.IsSome, event
                    | _ -> false, None
                let selections = access.Selection |> List.forall (fun selection ->
                    match revision.Nodes.TryFind selection.Decision with
                    | Some { Kind = SemanticKind.CaseElimination(subject, arms) }
                        when subject = selection.Scrutinee && selection.Arm >= 0 && selection.Arm < arms.Length ->
                        let arm = arms[selection.Arm]
                        (match arm.Pattern with Pattern.Union(_, ordinal, _, _) -> Some ordinal | _ -> None) = selection.CaseOrdinal
                        && arm.Guard.IsNone && selection.Guard.IsNone
                    | _ -> false)
                let contexts = cleanup.Points |> List.filter (fun point -> point.Site = access.Site) |> List.map _.Context |> List.distinct
                let occurrences = cleanup.Points |> List.map (fun point -> point.Site, point.Context) |> List.distinct
                let selectionAt context =
                    context |> List.mapi (fun index ordinal ->
                        occurrences |> List.tryFind (fun (_, parent) -> parent = List.take index context)
                        |> Option.bind (fun (site, _) -> cleanup.Cases |> List.tryFind (fun row -> row.Site = site))
                        |> Option.bind (fun row ->
                            if ordinal > 0 && ordinal <= row.Arms.Length then
                                let arm = row.Arms[ordinal - 1]
                                Some { Decision = row.Site; Scrutinee = row.Subject; Arm = ordinal - 1; CaseOrdinal = arm.Ordinal; Guard = None }
                            else None)) |> List.choose id
                let selectionCurrent =
                    if node.Type = resource.HandleType && access.Kind <> BoundaryResourceAccessKind.OptionTag then
                        match contexts |> List.map selectionAt |> List.distinct with
                        | [expected] -> access.Selection = expected
                        | _ -> false
                    else not contexts.IsEmpty && access.Selection.IsEmpty
                key = access.Site && cleanup.Acquisition = access.Acquisition && cleanup.Declaration = access.Declaration
                && (match acquisition.Resource with
                    | Some(BoundaryResourceUse.AcquireNullable original) -> original.Declaration = access.Declaration && original.Cleanup = access.Cleanup
                    | _ -> false)
                && incidence && selections && selectionCurrent
                && (expectedEvent |> Option.forall (fun event ->
                    cleanup.Points |> List.exists (fun point -> point.Site = access.Site && point.Port = EvaluationPort.Exit && point.Event = Some event)))
                && Set.isSubset (Set.ofList [access.Site; access.Source; access.Cleanup]) access.Participants
            | _ -> false

        [
            let resourceCalls = boundary.Calls.Values |> Seq.filter (fun call -> call.Resource.IsSome) |> Seq.toList
            if not resourceCalls.IsEmpty || not boundary.ResourceAccesses.IsEmpty then
                match boundary.ResourceEvidence with
                | Some evidence ->
                    let rootsAgree = evidence.Roots |> List.forall (fun (owner, implementation, body) ->
                        match revision.Nodes.TryFind owner, revision.Nodes.TryFind implementation with
                        | Some { Kind = SemanticKind.Binding(_, false, _, _); Children = [actual] },
                          Some { Kind = SemanticKind.Lambda(_, actualBody, [], _, _) } -> actual = implementation && actualBody = body
                        | _ -> false)
                    let models = resourceCalls |> List.choose (fun call ->
                        match call.Resource with
                        | Some(BoundaryResourceUse.AcquireNullable account) -> cleanupAt account.Cleanup
                        | _ -> None)
                    let modelRoots = models |> List.collect (fun model ->
                        model.Relations |> List.choose (fun row ->
                            match row.Role, row.Sources with
                            | ResourceEvaluationRole.Root, [owner; implementation] -> Some(owner, implementation, row.Target)
                            | _ -> None)) |> List.distinct |> List.sort
                    let modelRelations = models |> List.collect _.Relations |> List.distinct |> List.sort
                    if not rootsAgree || modelRoots <> List.sort evidence.Roots || modelRelations <> List.sort evidence.Relations then
                        yield { Part = "Emission.Boundary.ResourceEvaluation"; Node = None
                                Reason = "The complete original resource evaluation census or retained root incidence changed." }
                    if List.sort evidence.Accesses <> (boundary.ResourceAccesses |> Map.keys |> Seq.sort |> Seq.toList) then
                        yield { Part = "Emission.Boundary.ResourceAccesses"; Node = None
                                Reason = "The resource access inventory was withdrawn, duplicated or changed." }
                | None -> yield { Part = "Emission.Boundary.ResourceEvaluation"; Node = None; Reason = "Resource evidence requires its independently issued original source census." }
            for KeyValue(id, claim) in revision.CurrentClaims do
                match claim.Body with
                | ObligationBody.Pending reasons ->
                    if reasons.IsEmpty || (reasons |> List.exists System.String.IsNullOrWhiteSpace) || claim.Logic <> "" then
                        yield defect "CurrentClaims.Pending" id "A Pending claim requires nonempty reason strings and no solver logic."
                    let owners =
                        boundary.Calls.Values |> Seq.collect (fun call ->
                            call.Arguments |> List.indexed |> List.collect (fun (ordinal, operand) ->
                                operand.OptionalEntry |> Option.toList |> List.collect BoundaryOptionalEntryChoice.leaves |> List.choose (fun optional ->
                                    if optional.Obligation = id && claim.Kind = $"foreign-optional-entry-conversion-{ordinal}" then Some call.Site else None)))
                        |> Seq.toList
                    if owners.Length <> 1 then
                        yield defect "CurrentClaims.Pending.Owner" id "A Pending claim requires exactly one current optional-entry operand account."
                | _ -> ()
            for KeyValue(key, account) in boundary.CallbackAbsences do
                if key<>account.Quote || not(absenceAccountCurrent boundary account) then
                    yield defect "Emission.Boundary.CallbackAbsences" key "The absence promise differs from its exact current quoted content, original optional formal or independent hypothesis."
            for KeyValue(key, account) in boundary.BufferAbsences do
                if key <> account.Quote || not (bufferAbsenceAccountCurrent boundary account) then
                    yield defect "Emission.Boundary.BufferAbsences" key "The buffer absence promise differs from its exact current quoted content, target buffer formal, or independent hypothesis."
            for KeyValue(_, call) in boundary.Calls do
                if not (resourceCall call) then
                    yield defect "Emission.Boundary.Calls.Resource" call.Site "The resource call differs from its exact current conversion, cleanup or original source incidence."
            for KeyValue(key, access) in boundary.ResourceAccesses do
                if not (resourceAccess key access) then
                    yield defect "Emission.Boundary.ResourceAccesses.Incidence" key "The resource access differs from its exact source case, payload or immutable alias incidence."
            for KeyValue(key, resource) in boundary.ResourceDeclarations do
                yield! resourceDeclaration key resource
            for KeyValue(key, writable) in boundary.WritableBufferDeclarations do
                yield! writableDeclaration key writable
                if boundary.WritableBufferDeclarations.Values |> Seq.filter(fun row -> row.Declaration=writable.Declaration && row.Parameter=writable.Parameter) |> Seq.length <> 1 then
                    yield defect "Emission.Boundary.WritableBufferDeclarations.Contract" key "A writable buffer ordinal has duplicate declaration contracts."
            for KeyValue(key, writable) in boundary.WritableBufferUses do
                yield! writableUse key writable
            for KeyValue(key, roDecl) in boundary.ReadOnlyBufferDeclarations do
                yield! readOnlyDeclaration key roDecl
                if boundary.ReadOnlyBufferDeclarations.Values |> Seq.filter (fun row -> row.Declaration = roDecl.Declaration && row.Parameter = roDecl.Parameter) |> Seq.length <> 1 then
                    yield defect "Emission.Boundary.ReadOnlyBufferDeclarations.Contract" key "A read-only buffer ordinal has duplicate declaration contracts."
            for KeyValue(key, roUse) in boundary.ReadOnlyBufferUses do
                yield! readOnlyUse key roUse
            for KeyValue(key, viewDecl) in boundary.BorrowedResultViewDeclarations do
                yield! borrowedViewDeclaration key viewDecl
            for KeyValue(key, viewUse) in boundary.BorrowedResultViewUses do
                yield! borrowedViewUse key viewUse
            for KeyValue(key, entryArray) in boundary.CountedEntryArrays do
                yield! countedEntryArrayCheck key entryArray
            for KeyValue(key, placementDecl) in boundary.SharedBufferPlacements do
                yield! sharedBufferPlacementCheck key placementDecl
                if boundary.SharedBufferPlacements.Values |> Seq.filter (fun row -> row.Placement.Name = placementDecl.Placement.Name) |> Seq.length <> 1 then
                    yield defect "Emission.Boundary.SharedBufferPlacements.Layout" key "A shared-buffer placement name has duplicate declaration contracts."
            for KeyValue(key, viewUse) in boundary.SharedBufferViewUses do
                yield! sharedBufferViewUseCheck key viewUse
            for KeyValue(_, imported) in boundary.Imports do
                match imported.Result with
                | Some(BoundaryScalar.BorrowedBytes decl) ->
                    let hasDecl =
                        boundary.BorrowedResultViewDeclarations.TryFind decl
                        |> Option.exists (fun row -> row.Declaration = imported.Binding && row.Descriptor = imported.Identity)
                    if not hasDecl then
                        yield defect "Emission.Boundary.Imports.Result" imported.Identity "A BorrowedBytes return requires a matching BorrowedResultViewDeclaration."
                | _ -> ()
                if imported.Parameters |> List.exists (fun (_, scalar) -> match scalar with BoundaryScalar.BorrowedBytes _ -> true | _ -> false) then
                    yield defect "Emission.Boundary.Imports.Parameters" imported.Identity "BorrowedBytes is permitted only as a foreign return, never as a parameter."
            for KeyValue(_, call) in boundary.Calls do
                for ordinal,operand in List.indexed call.Arguments do
                    match operand.Abi with
                    | BoundaryScalar.WritableBytes declaration ->
                        if call.Entry.IsSome ||
                           not(boundary.WritableBufferUses.TryFind(call.Site,ordinal) |> Option.exists(fun row->row.Declaration=declaration)) then
                            yield defect "Emission.Boundary.Calls.WritableBuffer" call.Site "A writable byte operand requires its exact direct-call per-use account."
                    | BoundaryScalar.ReadOnlyBytes declaration ->
                        let absentOnly =
                            operand.BufferAbsence
                            |> Option.exists (fun choice ->
                                BoundaryBufferAbsenceChoice.leaves choice
                                |> List.forall (fun leaf -> leaf.CaseOrdinal = 0 && leaf.Payload.IsNone))
                        let hasBufferUse =
                            boundary.ReadOnlyBufferDeclarations.TryFind declaration
                            |> Option.bind (fun roDecl ->
                                nonFixedFormalIndex roDecl.DeclarationFacts roDecl.Descriptor roDecl.Parameter
                                |> Option.filter (fun formalOrd -> formalOrd = ordinal)
                                |> Option.bind (fun _ -> boundary.ReadOnlyBufferUses.TryFind(call.Site, roDecl.Parameter)))
                            |> Option.exists (fun row -> row.Declaration = declaration)
                        if call.Entry.IsSome || (not absentOnly && not hasBufferUse) then
                            yield defect "Emission.Boundary.Calls.ReadOnlyBuffer" call.Site "A read-only buffer operand requires its exact direct-call zero-copy or path-termination account."
                    | BoundaryScalar.BorrowedBytes _ ->
                        yield defect "Emission.Boundary.Calls.BorrowedBytes" call.Site "BorrowedBytes is permitted only as a foreign return, never as a call argument."
                    | _ -> ()
            for KeyValue(key, invocation) in boundary.CallbackInvocations do
                let part = "Emission.Boundary.CallbackInvocations"
                if key <> invocation.Identity then
                    yield defect (part + ".Identity") key "A callback invocation is filed under a different quotation."
                match boundary.Imports.TryFind invocation.Import with
                | Some imported when
                    (nonFixedFormalIndex imported.DeclarationFacts imported.Identity invocation.Parameter
                     |> Option.bind (fun fi -> List.tryItem fi imported.Parameters)) = Some(invocation.Formal, BoundaryScalar.Entry invocation.Identity) ->
                    for id in [invocation.Identity; invocation.Scope] do
                        yield! need (part + ".Declaration") "the receiving import's exact quotation facts" id
                            (imported.DeclarationFacts.ContainsKey id)
                    if not (Set.isSubset (Set.ofList [invocation.Identity; invocation.Scope; invocation.Import; invocation.Formal]) invocation.Participants) then
                        yield defect (part + ".Participants") key "The callback invocation omits its quotation, receiving import, formal or scope."
                | _ -> yield defect (part + ".Formal") key "The callback invocation differs from its receiving import's original native ordinal and Entry formal."
                let contract = invocation.Contract
                let scalar = function
                    | BAREWire.Descriptors.TypeRef.Integer(sign, bits) when bits > 0 -> Some(BoundaryScalar.Integer(bits, sign = BAREWire.Descriptors.Signedness.Signed))
                    | _ -> None
                let pointerWidthOk width =
                    width > 0 &&
                    match revision.Platform.Pointer with
                    | Ok ptrBits -> ptrBits = width
                    | Error _ -> false
                let isCallbackContextDescriptorType (ty: TypeIdentity) =
                    match ty with
                    | TypeIdentity.Application(constructor, []) ->
                        (constructor.Declaration.Module = ["BAREWire"; "Descriptors"] && constructor.Declaration.Name = "CallbackContextDescriptor") ||
                        (constructor.Declaration.Module = ["BAREWire"] && constructor.Declaration.Name = "Descriptors.CallbackContextDescriptor")
                    | _ -> false
                let hasCallbackPointerContract ordinal =
                    (boundary.CountedEntryArrays.Values |> Seq.exists (fun a -> a.Invocation = invocation.Identity && a.Contract.Argument = ordinal)) ||
                    (boundary.Imports.TryFind invocation.Import |> Option.exists (fun imported ->
                        let facts = imported.DeclarationFacts
                        facts |> Map.exists (fun quoteId quote ->
                            boundaryQuoteBinding facts quoteId |> Option.isSome &&
                            match quote.Form, quote.References with
                            | "quotation", [recordId] when quote.Children = quote.References ->
                                match facts.TryFind recordId, boundaryQuotedRecordFields facts quoteId with
                                | Some recFact, Some fields when isCallbackContextDescriptorType recFact.SourceType ->
                                    (fields.TryFind "Binding" |> Option.bind (factText facts) = Some contract.Binding) &&
                                    (fields.TryFind "Parameter" |> Option.bind (factNumber facts) = Some(bigint invocation.Parameter)) &&
                                    (fields.TryFind "Argument" |> Option.bind (factNumber facts) = Some(bigint ordinal)) &&
                                    (fields.TryFind "ContextParameter" |> Option.bind (factNumber facts) |> Option.exists (fun cp -> cp >= 0I))
                                | _ -> false
                            | _ -> false)))
                let parameterMatches ordinal (parameter: BAREWire.Descriptors.ParameterInfo) (actualScalar: BoundaryScalar option) =
                    if parameter.PassBy <> BAREWire.Descriptors.PassBy.Value then false
                    else
                        match parameter.Type, actualScalar with
                        | BAREWire.Descriptors.TypeRef.Integer(sign, bits), Some actual when bits > 0 ->
                            actual = BoundaryScalar.Integer(bits, sign = BAREWire.Descriptors.Signedness.Signed)
                        | BAREWire.Descriptors.TypeRef.Pointer width, Some actual when pointerWidthOk width ->
                            match actual with
                            | BoundaryScalar.ResourceHandle(decl, nullable) ->
                                boundary.ResourceDeclarations.ContainsKey decl ||
                                (decl = invocation.Formal &&
                                 (boundary.Imports.TryFind invocation.Import
                                  |> Option.exists (fun imp -> isBorrowedCallbackCHandle imp decl ordinal nullable)))
                            | BoundaryScalar.ReadOnlyBytes decl ->
                                boundary.CountedEntryArrays.TryFind decl
                                |> Option.exists (fun a -> a.Invocation = invocation.Identity && a.Contract.Argument = ordinal)
                            | BoundaryScalar.Integer(bits, false) when bits = width -> hasCallbackPointerContract ordinal
                            | _ -> false
                        | _ -> false
                let parametersOk =
                    contract.Signature.Parameters.Length = invocation.Signature.Parameters.Length &&
                    (contract.Signature.Parameters |> Array.mapi (fun ordinal paramDesc ->
                        parameterMatches ordinal paramDesc (List.tryItem ordinal invocation.Signature.Parameters)) |> Array.forall id)
                let result = scalar contract.Signature.ReturnType
                let resultMatches =
                    match contract.Signature.ReturnType with
                    | BAREWire.Descriptors.TypeRef.Void -> invocation.Signature.Result.IsNone
                    | _ -> result.IsSome && result = invocation.Signature.Result
                if contract.Parameter <> invocation.Parameter ||
                   contract.Signature.CallingConvention <> BAREWire.Descriptors.CallConv.CDecl ||
                   invocation.Signature.CallingConvention <> "CDecl" ||
                   (invocation.Signature.Parameters.IsEmpty && contract.Signature.ReturnType <> BAREWire.Descriptors.TypeRef.Void) ||
                   not parametersOk || not resultMatches then
                    yield defect (part + ".Signature") key "The callback signature differs from its complete nonempty CDecl receiving quotation and exact formal/result contract."
                if [contract.Binding; contract.Scope; contract.Hypothesis.Identity; contract.Hypothesis.Version; contract.Hypothesis.Source]
                   |> List.exists System.String.IsNullOrWhiteSpace then
                    yield defect (part + ".Provenance") key "The callback invocation has missing receiver, scope or trusted hypothesis provenance."
                let scopeKind =
                    boundary.Imports.TryFind invocation.Import |> Option.bind(fun imported ->
                        imported.DeclarationFacts.TryFind invocation.Scope |> Option.bind(fun quote ->
                            match quote.Form,quote.References with
                            | "quotation",[record] when quote.Children=quote.References ->
                                imported.DeclarationFacts.TryFind record |> Option.bind(fun row ->
                                    match row.SourceType with
                                    | TypeIdentity.Application(constructor,_) when row.Form="record" -> Some(constructor.Declaration.Name.Split('.') |> Array.last)
                                    | _ -> None)
                            | _ -> None))
                let expectedKind =
                    match invocation.Extent with
                    | BoundaryCallbackExtent.DuringCall -> "ScopedCallbackDescriptor"
                    | BoundaryCallbackExtent.ProcessExit _ -> "ProcessExitCallbackDescriptor"
                    | BoundaryCallbackExtent.Retained _ -> "RetainedCallbackDescriptor"
                if scopeKind<>Some expectedKind then
                    yield defect (part+".Extent") key "The callback extent differs from its exact source quotation type."
                let entryParameterName (facts: Map<NodeId, BoundaryDeclarationFact>) (imported: BoundaryImport) (formal: NodeId) =
                    imported.DeclarationPath |> List.tryPick (fun id ->
                        facts.TryFind id |> Option.bind (fun declaration ->
                            if declaration.Form <> "declaration-lambda" || declaration.References <> declaration.Children then None else
                            declaration.References |> List.tryFindIndex ((=) formal) |> Option.bind (fun ordinal -> List.tryItem ordinal declaration.Text))
                        |> Option.orElseWith (fun () ->
                            boundaryBindingValue facts id |> Option.bind (fun (_, lambda) ->
                                if lambda.Form = "lambda" && lambda.References = lambda.Children && lambda.Text.Length = lambda.References.Length then
                                    lambda.References |> List.tryFindIndex ((=) formal)
                                    |> Option.filter (fun ordinal -> ordinal < lambda.References.Length - 1)
                                    |> Option.bind (fun ordinal -> List.tryItem (ordinal + 1) lambda.Text)
                                else None)))
                match invocation.Extent with
                | BoundaryCallbackExtent.DuringCall -> ()
                | BoundaryCallbackExtent.Retained(owner, releases) ->
                    match boundary.Imports.TryFind invocation.Import with
                    | Some imported when not (Array.isEmpty releases) ->
                        let facts = imported.DeclarationFacts
                        let ownerOk =
                            owner <> invocation.Parameter &&
                            (nonFixedFormalIndex facts imported.Identity owner
                             |> Option.exists (fun ownerFormalIdx ->
                                 nonFixedFormalIndex facts imported.Identity invocation.Parameter <> Some ownerFormalIdx &&
                                 (imported.Parameters |> List.tryItem ownerFormalIdx |> Option.isSome)))
                        let scopeRecord = boundaryQuotedRecordFields facts invocation.Scope
                        let bindingMatches =
                            scopeRecord |> Option.bind (Map.tryFind "Binding") |> Option.bind (factText facts) = Some contract.Binding
                        let ownerMatches =
                            scopeRecord |> Option.bind (Map.tryFind "Owner") |> Option.bind (factNumber facts) = Some(bigint owner)
                        let releasesMatches =
                            scopeRecord |> Option.bind (Map.tryFind "Releases") |> Option.exists (fun arrId -> retentionReleasesMatch facts arrId releases)
                        let parameterMatches =
                            entryParameterName facts imported invocation.Formal
                            |> Option.exists (fun formalName ->
                                not (System.String.IsNullOrWhiteSpace formalName) &&
                                (scopeRecord |> Option.bind (Map.tryFind "Parameter") |> Option.bind (factText facts) = Some formalName))
                        if not (ownerOk && bindingMatches && ownerMatches && releasesMatches && parameterMatches) then
                            yield defect (part + ".RetainedExtent") key "The retained callback differs from its exact RetainedCallbackDescriptor owner or retirement quotation."
                    | _ -> yield defect (part + ".RetainedExtent") key "A retained callback requires a valid foreign owner ordinal and non-empty retirement contract."
                | BoundaryCallbackExtent.ProcessExit(anchor, status) ->
                    match boundary.Imports.TryFind invocation.Import with
                    | Some imported when imported.Result=Some(BoundaryScalar.Integer(32,true)) &&
                                         invocation.Signature.Parameters.IsEmpty && invocation.Signature.Result.IsNone &&
                                         contract.Signature.ReturnType=BAREWire.Descriptors.TypeRef.Void ->
                        let facts=imported.DeclarationFacts
                        let scopeRecord = boundaryQuotedRecordFields facts invocation.Scope
                        let statusMatches = scopeRecord |> Option.bind(fun fields -> fields.TryFind "SuccessStatus")
                                            |> Option.bind facts.TryFind |> Option.exists(fun value ->
                                                value.Form="integer" && value.Numbers=[bigint status] && value.References.IsEmpty)
                        let textMatches field expected =
                            scopeRecord |> Option.bind(fun fields -> fields.TryFind field) |> Option.bind facts.TryFind
                            |> Option.exists(fun value -> value.Form="string" && value.Text=[expected] && value.References.IsEmpty)
                        let parameterName = entryParameterName facts imported invocation.Formal
                        if not(textMatches "Binding" contract.Binding) || not(parameterName |> Option.exists(textMatches "Parameter")) then
                            yield defect (part+".ProcessExitReceiver") key "The process-exit quotation differs from its exact receiving declaration and original formal name."
                        let anchorMatches =
                            match scopeRecord |> Option.bind(fun fields -> fields.TryFind "ExitBinding") |> Option.bind facts.TryFind, anchor with
                            | Some value, None -> (value.Form="case" || value.Form="settled-case") && value.Text=["None"] && value.References.IsEmpty
                            | Some value, Some selected when (value.Form="case" || value.Form="settled-case") && value.Text=["Some"] ->
                                match value.References with
                                | [text] ->
                                    match facts.TryFind text, revision.SourceReadings.ContextHeaders.TryFind imported.Scope with
                                    | Some literal, Some header ->
                                        literal.Form="string" && literal.Text.Length=1 &&
                                        header.Identity=imported.Scope &&
                                        (boundary.Imports.Values |> Seq.exists(fun target ->
                                            target.Binding=selected && target.Scope=imported.Scope &&
                                            target.Library=imported.Library && target.Result.IsNone && target.CallingConvention="CDecl" &&
                                            (target.Parameters |> List.map snd)=[BoundaryScalar.Integer(32,true)] &&
                                            (target.DeclarationFacts.TryFind selected |> Option.exists(fun binding ->
                                                binding.Form="binding" && List.tryHead binding.Numbers=Some 0I && binding.Parent=Some target.Scope &&
                                                binding.Children=binding.References &&
                                                match binding.Text with [name] -> literal.Text=[header.Name+"."+name] | _ -> false))))
                                    | _ -> false
                                | _ -> false
                            | _ -> false
                        if not statusMatches || not anchorMatches then
                            yield defect (part+".ProcessExitDeclaration") key "The process-exit extent differs from its exact immutable status and selected optional anchor declaration."
                    | _ -> yield defect (part+".ProcessExitSignature") key "A process-exit declaration requires a signed32 registration result and exact zero-argument void callback."
            for KeyValue(key, entry) in boundary.ClosedEntries do
                let part = "Emission.Boundary.ClosedEntries"
                if key <> entry.Formation then
                    yield defect (part + ".Formation") key "A closed native entry is filed under a different formation."
                match boundary.CallbackInvocations.TryFind entry.Invocation,
                      revision.Emission.Callable.Declarations.TryFind entry.Implementation,
                      revision.Emission.Callable.Carriers.TryFind entry.Formation with
                | Some invocation, Some declaration, Some carrier ->
                    match invocation.Extent with
                    | BoundaryCallbackExtent.DuringCall when not entry.Registrations.IsEmpty ->
                        yield defect (part+".Registrations") key "A synchronous callback cannot carry process-exit registration uses."
                    | BoundaryCallbackExtent.ProcessExit _ ->
                        let expected =
                            boundary.Calls.Values |> Seq.collect(fun call ->
                                call.Arguments |> List.choose(fun operand ->
                                    if operand.Abi=BoundaryScalar.Entry invocation.Identity && entry.Transport.Contains operand.Actual then Some call else None))
                            |> Seq.collect(fun call -> revision.Emission.Numeric.ForeignResultUses |> List.choose(fun sourceUse ->
                                if sourceUse.Application.Call=call.Site && (boundary.Imports.TryFind invocation.Import |> Option.exists(fun imported -> sourceUse.Application.Declaration=imported.Binding)) then
                                    Some(call.Site, invocation.Parameter, sourceUse.Application.Context) else None)) |> Set.ofSeq
                        if entry.Registrations.IsEmpty || (entry.Registrations |> Map.keys |> Set.ofSeq)<>expected then
                            yield defect (part+".Registrations") key "The process-exit registration census differs from its current call and per-application result contexts."
                        for KeyValue((callId,parameter,context),registration) in entry.Registrations do
                            let source = revision.Emission.Numeric.ForeignResultUses |> List.tryFind(fun source ->
                                source.Application.Call=callId && source.Application.Context=context &&
                                (boundary.Imports.TryFind invocation.Import |> Option.exists(fun imported -> source.Application.Declaration=imported.Binding)))
                            match boundary.Calls.TryFind callId, source with
                            | Some call, Some source when registration.Call=callId && registration.Parameter=parameter && registration.Context=context &&
                                registration.Result=callId && registration.Formation=key && registration.Invocation=entry.Invocation &&
                                parameter=invocation.Parameter && call.Import=invocation.Import && call.Result=Some(BoundaryScalar.Integer(32,true)) &&
                                (call.Arguments |> List.tryItem parameter |> Option.exists(fun operand -> entry.Transport.Contains operand.Actual)) ->
                                let support = match source.Participants with ParticipantEvidence.Established rows -> rows |> List.map _.Node |> Set.ofList | _ -> Set.empty
                                if support.IsEmpty || not(Set.isSubset (Set.union support (Set.ofList(callId::context))) registration.Participants) ||
                                   not(Set.isSubset registration.Participants entry.Participants) then
                                    yield defect (part+".RegistrationParticipants") key "The registration lost its current caller/context dependency support."
                            | _ -> yield defect (part+".RegistrationResult") key "The registration differs from its exact receiving application, original formation or signed32 result."
                    | _ -> ()
                    let unitParameterOmission =
                        invocation.Contract.Signature.Parameters.Length = 0 &&
                        invocation.Contract.Signature.ReturnType = BAREWire.Descriptors.TypeRef.Void &&
                        invocation.Signature.Parameters.IsEmpty && invocation.Signature.Result.IsNone &&
                        (match declaration.Parameters with
                         | [(_, ty, formal)] ->
                             entry.Formals = [formal] && TypeIdentity.isUnit ty &&
                             (revision.Nodes.TryFind formal |> Option.exists (fun node -> TypeIdentity.isUnit node.Type)) &&
                             revision.Emission.Callable.UnitNodes.Contains formal &&
                             revision.Emission.Numeric.OccurrenceRepresentations.TryFind formal = Some(Ok(ValueRepresentation.Scalar SettledSlot.Unit))
                         | _ -> false)
                    if invocation.Signature.Parameters.IsEmpty && not unitParameterOmission then
                        yield defect (part + ".UnitParameters") key "A zero-argument void callback requires its exact sole source unit formal and current unit representation."
                    let lifetime = carrier.Contract |> Result.toOption |> Option.bind revision.Emission.Callable.Contracts.TryFind
                    let lifetimeMatches =
                        match lifetime with
                        | Some { Kind = CallableKind.NativeEntry; Convention = CallableConvention.CompilerOwnedPortable convention } ->
                            convention.CodeLifetime = entry.Lifetime && entry.Lifetime.Binding = entry.Declaration &&
                            entry.Lifetime.Implementation = entry.Implementation
                        | _ -> false
                    if not lifetimeMatches then
                        yield defect (part + ".Lifetime") key "The closed entry differs from its original ProgramImage code lifetime contract."
                    match carrier.Contract with
                    | Ok identity when entry.Participants.Contains identity &&
                         (entry.Participants |> Set.forall (fun id ->
                             not (revision.Emission.Callable.Contracts.ContainsKey id) || id = identity)) -> ()
                    | _ -> yield defect (part + ".Participants") key "The closed entry omits its own original callable contract or names another contract as support."
                    if carrier.Kind <> CallableKind.NativeEntry || carrier.Formation <> key || carrier.Implementation <> entry.Implementation ||
                       Option.isSome carrier.Environment || carrier.EnvironmentValue.IsSome ||
                       carrier.OmittedParameters <> (if unitParameterOmission then Set.ofList entry.Formals else Set.empty) ||
                       not declaration.Captures.IsEmpty || declaration.Result <> entry.Body ||
                       (declaration.Parameters |> List.map (fun (_, _, id) -> id)) <> entry.Formals ||
                       (not unitParameterOmission && entry.Formals.Length <> invocation.Signature.Parameters.Length) || entry.ParameterAdaptations.Length <> entry.Formals.Length ||
                       (unitParameterOmission && entry.ParameterAdaptations <> [None]) then
                        yield defect (part + ".Declaration") key "The closed entry differs from its original capture-free implementation, body or complete ordered native formals."
                    let addressMatches =
                        match revision.Codata.FunctionPointers.TryFind key, revision.Emission.Callable.NativeEntries.TryFind entry.Implementation with
                        | Some(FunctionPointerPlan.Address(symbol, implementation)), Some native ->
                            implementation = entry.Implementation && native = symbol
                        | _ -> false
                    if not addressMatches then
                        yield defect (part + ".Plan") key "The closed entry lacks its exact original typed address and native symbol plan."
                    let formationMatches =
                        match revision.Nodes.TryFind key with
                        | Some { Kind = SemanticKind.Application(callee, [operand]); Children = children } when
                            operand = entry.Operand && children = [callee; operand] ->
                            revision.Nodes.TryFind callee |> Option.exists (fun node ->
                                match node.Kind with
                                | SemanticKind.Intrinsic {Module = IntrinsicModule.FnPtr; Operation = "ofFunction"} -> true
                                | _ -> false)
                        | _ -> false
                    if not formationMatches then
                        yield defect (part + ".Formation") key "The closed entry differs from its original typed ofFunction formation and operand."
                    if entry.ResultAdaptation <> revision.Codata.ReturnMeets.TryFind entry.Implementation then
                        yield defect (part + ".ResultAdaptation") key "The closed entry result adaptation differs from its exact original return meet."
                    if invocation.Contract.Signature.ReturnType = BAREWire.Descriptors.TypeRef.Void then
                        let unitBody =
                            revision.Nodes.TryFind entry.Body
                            |> Option.exists (fun body -> TypeIdentity.isUnit body.Type)
                        if not unitBody || not (revision.Emission.Callable.UnitNodes.Contains entry.Body) ||
                           invocation.Signature.Result.IsSome || entry.ResultAdaptation.IsSome ||
                           revision.Codata.ReturnMeets.ContainsKey entry.Implementation ||
                           revision.Emission.Numeric.Values.ContainsKey entry.Body then
                            yield defect (part + ".UnitResult") key "A void native callback requires its actual unit source body and no numeric result or return adaptation."
                    if entry.Formals.Length = entry.ParameterAdaptations.Length then
                        for formal, adaptation in List.zip entry.Formals entry.ParameterAdaptations do
                            for meet in Option.toList adaptation do
                                yield! adaptationRow (part + ".ParameterAdaptations") entry.Implementation formal meet
                    if not (Set.isSubset (Set.ofList ([entry.Formation; entry.Operand; entry.Declaration; entry.Implementation; entry.Body; entry.Invocation;
                                                       entry.Lifetime.Module; entry.Lifetime.Binding; entry.Lifetime.Implementation] @ entry.Formals)) entry.Participants) ||
                       not (Set.isSubset entry.Transport entry.Participants) || not (entry.Transport.Contains key) || not (entry.Transport.Contains entry.Operand) then
                        yield defect (part + ".Participants") key "The closed entry omits original code, lifetime, signature or immutable transport support."
                | _ -> yield defect (part + ".Account") key "The closed entry lacks its exact invocation, original callable declaration or native carrier."
            for KeyValue(_, call) in boundary.Calls do
                let canonical operand=
                    let current=revision.Codata.Meets.TryFind call.Site |> Option.defaultValue []
                                |> List.filter(fun meet->meet.Operand=operand) |> List.distinct
                    match current with []->Some None | [meet]->Some(Some meet) | _->None
                match call.Result with
                | Some(BoundaryScalar.Integer _ | BoundaryScalar.Boolean) ->
                    if canonical call.Site<>Some call.ResultAdaptation then
                        yield defect "Emission.Boundary.Calls.ResultAdaptation" call.Site "The boundary result adaptation differs from its exact current source numeric meet."
                    for meet in Option.toList call.ResultAdaptation do
                        yield! adaptationRow "Emission.Boundary.Calls.ResultAdaptation" call.Site call.Site meet
                | _ -> ()
                for ordinal, operand in List.indexed call.Arguments do
                    if operand.OptionalEntry.IsSome && (match operand.Abi with BoundaryScalar.Entry _ -> false | _ -> true) then
                        yield defect "Emission.Boundary.Calls.OptionalEntry" call.Site "An optional-entry account requires its original Entry formal."
                    if operand.BufferAbsence.IsSome && (match operand.Abi with BoundaryScalar.ReadOnlyBytes _ | BoundaryScalar.WritableBytes _ -> false | _ -> true) then
                        yield defect "Emission.Boundary.Calls.BufferAbsence" call.Site "A buffer-absence account requires its original ReadOnlyBytes or WritableBytes formal."
                    match operand.Abi with
                    | BoundaryScalar.ReadOnlyBytes decl | BoundaryScalar.WritableBytes decl ->
                      for selected in (operand.BufferAbsence |> Option.toList |> List.collect BoundaryBufferAbsenceChoice.leaves) do
                        let absenceOk =
                            (selected.CaseOrdinal = 0 && selected.Payload.IsNone || selected.CaseOrdinal = 1 && selected.Payload.IsSome) &&
                            List.contains operand.Actual selected.Transport && List.contains selected.Construction selected.Transport &&
                            (boundary.BufferAbsences.TryFind selected.Absence |> Option.exists (fun row ->
                                row.Import = call.Import &&
                                (boundary.Imports.TryFind call.Import |> Option.bind (fun imp -> nonFixedFormalIndex imp.DeclarationFacts imp.Identity row.Parameter) = Some ordinal) &&
                                row.Formal = operand.Formal &&
                                row.BufferDeclaration = decl && bufferAbsenceAccountCurrent boundary row)) &&
                            (match revision.CurrentClaims.TryFind selected.Obligation with
                             | Some claim when List.contains claim revision.Obligations && claim.Kind = $"foreign-buffer-absence-conversion-{ordinal}" ->
                                 match claim.Body with
                                 | ObligationBody.BufferAbsenceArgumentConversion model ->
                                     let expectedArms =
                                         [ { BufferAbsencePlanArm.CaseOrdinal = 0; Choice = BufferAbsencePlanChoice.AbsentNull }
                                           { BufferAbsencePlanArm.CaseOrdinal = 1; Choice = BufferAbsencePlanChoice.RequiresNonNullBuffer } ]
                                     model.Call = call.Site && model.Parameter = ordinal && model.Actual = operand.Actual &&
                                     model.Construction = selected.Construction && model.SourceCase = selected.CaseOrdinal &&
                                     model.Absence = selected.Absence && model.Arms = expectedArms
                                 | _ -> false
                             | _ -> false)
                        if not absenceOk then
                            yield defect "Emission.Boundary.Calls.BufferAbsence" call.Site "The optional buffer absence conversion differs from its BufferAbsenceContract or call-site NULL plan."
                    | _ -> ()
                    match operand.Abi with
                    | BoundaryScalar.Integer _ | BoundaryScalar.Boolean ->
                        if canonical operand.Actual<>Some operand.Adaptation then
                            yield defect "Emission.Boundary.Calls.Arguments.Adaptation" call.Site "The boundary argument adaptation differs from its exact current source numeric meet."
                        for meet in Option.toList operand.Adaptation do
                            yield! adaptationRow "Emission.Boundary.Calls.Arguments.Adaptation" call.Site operand.Actual meet
                    | BoundaryScalar.Entry invocation ->
                      match operand.OptionalEntry with
                      | Some choice ->
                        let conditionalCurrent =
                            match choice with
                            | BoundaryOptionalEntryChoice.Direct _ -> true
                            | BoundaryOptionalEntryChoice.Conditional(selection, tagProjection, whenTrue, whenFalse) ->
                                let callable = revision.Emission.Callable
                                let selections = callable.AggregateValues.TryFind selection |> Option.defaultValue []
                                                 |> List.filter (fun row -> row.Operation = CallableAggregateOperation.Select)
                                let registerIntType = function
                                    | TypeIdentity.Numeric(
                                        CarrierIdentity.Constructor {
                                            Declaration = { Module = []; Name = "int" }
                                            Parameters = []
                                            NativeKind = Some(NTUKind.NTUint(NTUWidth.Resolved WidthDimension.Register))
                                        },
                                        dim) -> dim.Bases.IsEmpty && dim.Vars.IsEmpty
                                    | TypeIdentity.Application(
                                        {
                                            Declaration = { Module = []; Name = "int" }
                                            Parameters = []
                                            NativeKind = Some(NTUKind.NTUint(NTUWidth.Resolved WidthDimension.Register))
                                        },
                                        []) -> true
                                    | _ -> false
                                let tagProjectionCurrent =
                                    match revision.Nodes.TryFind tagProjection, revision.Nodes.TryFind operand.Actual with
                                    | Some { Kind = SemanticKind.DUGetTag(tagTarget, unionType); Children = [tagChild]; Type = tagType; ValueRange = tagRange },
                                      Some actualNode ->
                                        tagTarget = operand.Actual &&
                                        tagChild = operand.Actual &&
                                        unionType = actualNode.Type &&
                                        registerIntType tagType &&
                                        tagRange = Some(ValueRange.Bounded(0I, 1I)) &&
                                        call.Participants.Contains tagProjection &&
                                        (revision.Nodes.TryFind call.Site |> Option.exists (fun siteNode -> List.contains tagProjection siteNode.Children)) &&
                                        (revision.Emission.Numeric.Values.TryFind tagProjection
                                         |> Option.exists (fun carrier ->
                                             carrier.Site = tagProjection &&
                                             carrier.SourceType = tagType &&
                                             carrier.Range = ValueRange.Bounded(0I, 1I) &&
                                             carrier.Participants.Contains operand.Actual))
                                    | _ -> false
                                match selections with
                                | [selected] when tagProjectionCurrent ->
                                    let actual = callable.AggregateValues.TryFind operand.Actual |> Option.defaultValue []
                                                 |> List.filter (fun row -> row.Slot = selected.Slot)
                                    let path =
                                        match actual with
                                        | [row] when row.Operation = CallableAggregateOperation.Select && row.Occurrence = selection -> Some [operand.Actual]
                                        | [row] when row.Operation = CallableAggregateOperation.Transport && row.Aggregate = selection &&
                                                     List.tryLast row.FormationInputs = Some selection -> Some (operand.Actual :: row.FormationInputs)
                                        | _ -> None
                                    match selected.Selection, path, callable.AggregateDependencies.TryFind operand.Actual with
                                    | Some held, Some path, Some account ->
                                        held.WhenTrue = whenTrue.Construction && held.WhenFalse = whenFalse.Construction &&
                                        selected.Occurrence = selection && selected.Aggregate = selection &&
                                        whenTrue.Construction <> whenFalse.Construction && whenTrue.Obligation <> whenFalse.Obligation &&
                                        Set.ofList [whenTrue.CaseOrdinal; whenFalse.CaseOrdinal] = Set.ofList [0; 1] &&
                                        whenTrue.Transport = Set.ofList (whenTrue.Construction :: path) &&
                                        whenFalse.Transport = Set.ofList (whenFalse.Construction :: path) &&
                                        account.Occurrence = operand.Actual && List.contains selected account.Values &&
                                        (account.Sources |> List.exists (fun source -> source.Node = held.Condition))
                                    | _ -> false
                                | _ -> false
                        if not conditionalCurrent then
                            yield defect "Emission.Boundary.Calls.OptionalEntry" call.Site "The conditional optional entry differs from its exact source selection, option-tag projection, actual transport, arm order or claim identities."
                        for optional in BoundaryOptionalEntryChoice.leaves choice do
                          let part = "Emission.Boundary.Calls.OptionalEntry"
                          let callable = revision.Emission.Callable
                          let constructions = callable.AggregateValues.TryFind optional.Construction |> Option.defaultValue []
                                              |> List.filter (fun row -> row.Occurrence = optional.Construction && row.Operation = CallableAggregateOperation.Construct)
                          let selected = callable.AggregateValues.TryFind operand.Actual |> Option.defaultValue []
                          let receiving = boundary.CallbackInvocations.TryFind invocation
                          let sourceType = revision.Nodes.TryFind operand.Actual |> Option.map _.Type
                          let nominalOption =
                              match sourceType with
                              | Some(TypeIdentity.Application(constructor, [TypeIdentity.Application(entry, [TypeIdentity.Function _])])) ->
                                  constructor = {Declaration = {Module = []; Name = "option"}; Parameters = [TypeParamKind.Type]; NativeKind = None} &&
                                  entry.NativeKind = Some NTUKind.NTUfnptr
                              | _ -> false
                          let incidence =
                              match constructions, receiving, boundary.Imports.TryFind call.Import with
                              | [construction], Some receiver, Some imported ->
                                  let live =
                                      match revision.Nodes.TryFind optional.Construction with
                                      | Some { Kind = SemanticKind.UnionCase(_, caseOrdinal, payload) }
                                      | Some { Kind = SemanticKind.DUConstruct(_, caseOrdinal, payload, _) } ->
                                          caseOrdinal = optional.CaseOrdinal && payload = optional.Payload
                                      | _ -> false
                                  let current =
                                      selected |> List.exists (fun row ->
                                          let instance =
                                              match choice with
                                              | BoundaryOptionalEntryChoice.Conditional(selection, _, _, _) ->
                                                  conditionalCurrent && row.Slot = construction.Slot &&
                                                  ((row.Operation = CallableAggregateOperation.Select && row.Occurrence = selection) ||
                                                   (row.Operation = CallableAggregateOperation.Transport && row.Aggregate = selection))
                                              | BoundaryOptionalEntryChoice.Direct _ when operand.Actual=optional.Construction || row.FormationInputs |> List.contains optional.Construction -> true
                                              | BoundaryOptionalEntryChoice.Direct _ ->
                                                  let supplier =
                                                      if row.Operation=CallableAggregateOperation.Result then Some row.Occurrence
                                                      elif row.Operation=CallableAggregateOperation.Transport then Some row.Aggregate
                                                      else None
                                                  supplier |> Option.exists(fun site->
                                                      callable.AggregateValues.TryFind site |> Option.defaultValue []
                                                      |> List.exists(fun result->
                                                          result.Operation=CallableAggregateOperation.Result && result.Occurrence=site && result.Aggregate=site &&
                                                          result.Slot=row.Slot && result.Tag=construction.Tag && result.Alternatives=construction.Alternatives &&
                                                          (match result.FormationInputs with
                                                           | [_;_;_;_;_;ctor] when optional.Payload.IsNone -> ctor=optional.Construction
                                                           | [_;_;_;_;_;ctor;payload] -> ctor=optional.Construction && optional.Payload=Some payload
                                                           | _ -> false)))
                                          match choice with
                                          | BoundaryOptionalEntryChoice.Direct _ -> row.Slot = construction.Slot && row.Tag = construction.Tag && row.Alternatives = construction.Alternatives && instance
                                          | BoundaryOptionalEntryChoice.Conditional _ -> instance)
                                  let support =
                                      match callable.AggregateDependencies.TryFind operand.Actual with
                                      | Some account when account.Occurrence = operand.Actual ->
                                          let dependencies = account.Sources |> List.map _.Node |> Set.ofList
                                          Set.isSubset dependencies call.Participants &&
                                          Set.isSubset receiver.Participants call.Participants
                                      | _ -> false
                                  let typed =
                                      match callable.AggregateSlots.TryFind construction.Slot with
                                      | Some slot ->
                                          slot.Path = [CallableAggregatePathStep.UnionPayload(1, 0)] &&
                                          sourceType = Some slot.AggregateType && imported.SourceTypes.TryFind operand.Formal = sourceType
                                      | _ -> false
                                  live && current && support && typed && nominalOption && construction.Value = optional.Payload &&
                                  (construction.Tag |> Option.exists (fun tag ->
                                      tag.Constructor = optional.Construction && tag.CaseOrdinal = optional.CaseOrdinal &&
                                      tag.Payload = optional.Payload && tag.PayloadOrdinal = (optional.Payload |> Option.map (fun _ -> 0)))) &&
                                  receiver.Import = call.Import && receiver.Formal = operand.Formal &&
                                  nonFixedFormalIndex imported.DeclarationFacts imported.Identity receiver.Parameter = Some ordinal &&
                                  (match receiver.Extent with BoundaryCallbackExtent.DuringCall | BoundaryCallbackExtent.Retained _ -> true | BoundaryCallbackExtent.ProcessExit _ -> false) &&
                                  operand.Adaptation.IsNone &&
                                  (match optional.CaseOrdinal, optional.Payload, optional.Formation with
                                   | 0, None, None -> construction.Alternatives.IsEmpty
                                   | 1, Some payload, Some formation ->
                                       match boundary.ClosedEntries.TryFind formation, construction.Alternatives with
                                       | Some entry, [alternative] ->
                                           optionalCodeWitness revision entry receiver && entry.Transport.Contains payload &&
                                           alternative.Formation = formation && alternative.Carrier = formation &&
                                           alternative.EnvironmentPlacement.IsNone &&
                                           (match choice with
                                            | BoundaryOptionalEntryChoice.Direct _ -> optional.Transport.Contains payload && optional.Transport.Contains formation
                                            | BoundaryOptionalEntryChoice.Conditional _ -> entry.Transport.Contains formation)
                                       | _ -> false
                                   | _ -> false)
                              | _ -> false
                          if not incidence then
                              yield defect part call.Site "The optional callback differs from its exact current Option construction, tag, payload, closed entry or receiving ordinal."
                          let required = Set.ofList ([call.Site; call.Import; operand.Actual; operand.Formal; invocation; optional.Construction; optional.Obligation] @ Option.toList optional.Payload @ Option.toList optional.Formation)
                          if not (Set.isSubset required call.Participants) || not (Set.isSubset optional.Transport call.Participants) ||
                             not (optional.Transport.Contains operand.Actual) || not (optional.Transport.Contains optional.Construction) then
                              yield defect (part + ".Participants") call.Site "The optional callback omits its exact source selection, transport, invocation or conversion claim support."
                          let claimMatches =
                              let expectedSupport =
                                  match callable.AggregateDependencies.TryFind operand.Actual,boundary.Imports.TryFind call.Import,boundary.CallbackInvocations.TryFind invocation with
                                  | Some account,Some imported,Some receiver when account.Occurrence=operand.Actual && not account.Slots.IsEmpty &&
                                      (account.Slots |> List.forall(fun slot->account.Participants |> List.exists(fun participant->participant.Node=slot.Identity && participant.Role=ParticipantRole.AggregateSlot))) ->
                                      let own=account.Sources |> List.map _.Node |> Set.ofList
                                      let extra=if optional.Payload.IsSome then Set.empty else boundary.CallbackAbsences.Values |> Seq.filter(fun row->row.Import=call.Import && nonFixedFormalIndex imported.DeclarationFacts imported.Identity row.Parameter = Some ordinal && row.Invocation=invocation) |> Seq.collect(fun row->row.DeclarationFacts |> Map.keys) |> Set.ofSeq
                                      Some(Set.unionMany[own;optional.Transport;Set.ofList[call.Site;call.Import;call.Callee;operand.Actual;operand.Formal;optional.Construction];imported.Participants;receiver.Participants;extra])
                                  | _ -> None
                              let expectedReasons =
                                  if optional.CaseOrdinal = 0 then
                                      ["Selected-target optional-entry conversion and the foreign nullable-acceptance premise remain Pending."]
                                  else ["Selected-target optional-entry conversion remains Pending."]
                              match revision.CurrentClaims.TryFind optional.Obligation with
                              | Some claim ->
                                  let bodyMatches =
                                      match claim.Body with
                                      | ObligationBody.Pending reasons ->
                                          claim.Logic = "" && claim.Statement = "The exact source Option selection requires an admitted target boundary conversion." && reasons=expectedReasons
                                      | ObligationBody.OptionalEntryArgumentConversion model ->
                                          let arms = [{CaseOrdinal=0;Choice=OptionalEntryPlanChoice.PendingAbsence;Formation=None}
                                                      {CaseOrdinal=1;Choice=OptionalEntryPlanChoice.ClosedEntry;Formation=Some model.Formation}]
                                          model.Call=call.Site && model.Parameter=ordinal && model.Actual=operand.Actual &&
                                          model.Construction=optional.Construction && model.SourceCase=1 && optional.CaseOrdinal=1 &&
                                          optional.Payload=Some model.Payload && optional.Formation=Some model.Formation &&
                                          model.Invocation=invocation && model.Arms=arms &&
                                          (revision.Emission.Callable.AggregateDependencies.TryFind operand.Actual |> Option.exists(fun account->
                                              match account.Values |> List.filter(fun value->value.Operation=CallableAggregateOperation.Result) with
                                              | [] -> model.ResultRetirement.IsNone
                                              | [row] -> row.ResultRetirement=Option.map Ok model.ResultRetirement &&
                                                         (model.ResultRetirement |> Option.exists(fun retirement->retirement.Receiver=call.Site && retirement.Actual=operand.Actual && retirement.Construction=optional.Construction && account.MemoryPolicy=Some retirement.Policy))
                                              | _ -> false)) &&
                                          claim.Logic="QF_LIA" && claim.Statement="The exact source Some selection has complete finite native-choice plan correspondence; target realization remains an artifact obligation."
                                      | ObligationBody.OptionalEntryAbsenceArgumentConversion model ->
                                          let arms=[{OptionalEntryAbsencePlanArm.CaseOrdinal=0;Choice=OptionalEntryAbsencePlanChoice.AbsentEntry};{OptionalEntryAbsencePlanArm.CaseOrdinal=1;Choice=OptionalEntryAbsencePlanChoice.RequiresClosedEntry}]
                                          model.Call=call.Site && model.Parameter=ordinal && model.Actual=operand.Actual && model.Construction=optional.Construction && model.SourceCase=0 &&
                                          optional.CaseOrdinal=0 && optional.Payload.IsNone && optional.Formation.IsNone && model.Arms=arms &&
                                          (revision.Emission.Callable.AggregateDependencies.TryFind operand.Actual |> Option.exists(fun account->
                                              match account.Values |> List.filter(fun value->value.Operation=CallableAggregateOperation.Result) with
                                              | [] -> model.ResultRetirement.IsNone
                                              | [row] -> row.ResultRetirement=Option.map Ok model.ResultRetirement &&
                                                         (model.ResultRetirement |> Option.exists(fun retirement->retirement.Receiver=call.Site && retirement.Actual=operand.Actual && retirement.Construction=optional.Construction && account.MemoryPolicy=Some retirement.Policy))
                                              | _ -> false)) &&
                                          (boundary.CallbackAbsences.TryFind model.Absence |> Option.exists(fun row->row.Quote=model.Absence && row.Import=call.Import && (boundary.Imports.TryFind call.Import |> Option.bind (fun imp -> nonFixedFormalIndex imp.DeclarationFacts imp.Identity row.Parameter) = Some ordinal) && row.Formal=operand.Formal && row.Invocation=invocation && absenceAccountCurrent boundary row)) &&
                                          claim.Logic="QF_LIA" && claim.Statement="The exact source None selection has complete finite absence-choice correspondence under its external binding hypothesis; target realization remains an artifact obligation."
                                      | _ -> false
                                  claim.Kind = $"foreign-optional-entry-conversion-{ordinal}" &&
                                  bodyMatches &&
                                  (revision.Obligations |> List.filter (fun row -> row.Id = claim.Id)) = [claim] &&
                                  // The live revision carries the complete grouped
                                  // claim sources; analytical F edges stay with Baker.
                                  (match revision.ObligationSources.TryFind optional.Obligation, expectedSupport with
                                   | Some [group], Some support ->
                                       Set.isSubset support call.Participants && group = List.distinct (call.Site :: Set.toList support)
                                   | _ -> false)
                              | _ -> false
                          if not claimMatches then
                              yield defect (part + ".Obligation") call.Site "The optional callback requires its exact existing Pending per-call conversion claim."
                      | None ->
                        let entries = boundary.ClosedEntries.Values |> Seq.filter (fun entry -> entry.Invocation = invocation && entry.Transport.Contains operand.Actual) |> Seq.toList
                        match boundary.CallbackInvocations.TryFind invocation, entries with
                        | Some receiving, [entry] when receiving.Import = call.Import && receiving.Formal = operand.Formal && operand.Adaptation.IsNone ->
                            let projection =
                                match revision.Nodes.TryFind operand.Actual with
                                | Some { Kind = SemanticKind.FieldGet _ } ->
                                    let rows =
                                        revision.Emission.Callable.AggregateValues.TryFind operand.Actual
                                        |> Option.defaultValue []
                                        |> List.filter (fun row -> row.Operation = CallableAggregateOperation.Project)
                                    match rows, revision.Emission.Callable.Carriers.TryFind entry.Formation with
                                    | [row], Some carrier ->
                                        match row.FormationInputs, row.Alternatives with
                                        | [_; formation], [alternative] ->
                                            row.Occurrence = operand.Actual && formation = entry.Formation &&
                                            alternative.Carrier = entry.Formation && alternative.Formation = entry.Formation &&
                                            carrier.Contract = Ok alternative.Contract &&
                                            revision.Emission.Callable.AggregateDependencies.ContainsKey operand.Actual
                                        | _ -> false
                                    | _ -> false
                                | Some { Kind = (SemanticKind.TupleGet _ | SemanticKind.DUEliminate _) } -> false
                                | Some _ -> true
                                | None -> false
                            if not projection then
                                yield defect "Emission.Boundary.Calls.CallbackProjection" call.Site "The projected callback argument lacks its exact original closed-entry aggregate account."
                        | _ -> yield defect "Emission.Boundary.Calls.CallbackEntry" call.Site "The callback argument lacks its exact receiving invocation and original closed-entry transport."
                    | _ -> ()
            for KeyValue(key, imported) in boundary.Imports do
                if key <> imported.Identity then
                    yield defect "Emission.Boundary.Imports.Identity" key "An import is filed under a different identity."

                let fixedOrdinals = imported.FixedSentinels |> List.map (fun (ordinal, _, _, _) -> ordinal)
                let nativeCount = imported.Parameters.Length + fixedOrdinals.Length
                let validFixed (ordinal, name, value: int, abi) =
                    let fits =
                        match abi with
                        | BoundaryFixedType.EntryPointer bits -> bits > 0
                        | BoundaryFixedType.Integer(bits, signed) when bits > 0 ->
                            let number = bigint value
                            (bits >= 32 && signed) || (bits >= 31 && not signed && value >= 0) ||
                            (bits < 32 && number >= (if signed then -(1I <<< (bits - 1)) else 0I) &&
                             number < (1I <<< (if signed then bits - 1 else bits)))
                        | _ -> false
                    ordinal >= 0 && ordinal < nativeCount && name <> "" && fits
                if (Set.ofList fixedOrdinals).Count <> fixedOrdinals.Length ||
                   not (List.forall validFixed imported.FixedSentinels) then
                    yield defect "Emission.Boundary.Imports.FixedSentinels" key "Fixed native slots require unique complete-vector ordinals, names and representable declared ABI values."
                let facts = imported.DeclarationFacts
                let declaredFixed =
                    descriptorParamRefs facts imported.Identity
                    |> Option.map (List.indexed >> List.filter (snd >> isFixedParam facts))
                    |> Option.defaultValue []
                let fixedMatches ((ordinal, parameter), (storedOrdinal, name, value: int, abi)) =
                    let fields = boundaryRecordFields facts parameter
                    let field name = fields |> Option.bind (Map.tryFind name)
                    let sentinel = field "PassBy" |> Option.bind (factCase facts "Fixed") |> Option.bind List.tryExactlyOne
                                   |> Option.bind (factCase facts "EntrySentinel") |> Option.bind List.tryExactlyOne |> Option.bind facts.TryFind
                    let valueMatches = sentinel |> Option.exists (fun pair ->
                        match pair.Form, pair.References with
                        | "tuple", [label; number] when pair.Children = pair.References ->
                            factText facts label = Some name && factNumber facts number = Some(bigint value)
                        | _ -> false)
                    let typeMatches =
                        match abi with
                        | BoundaryFixedType.EntryPointer bits -> field "Type" |> Option.bind (factPointer facts) = Some(bigint bits)
                        | BoundaryFixedType.Integer(bits, signed) -> field "Type" |> Option.bind (factInteger facts) = Some(signed, bigint bits)
                    ordinal = storedOrdinal && valueMatches && typeMatches
                if declaredFixed.Length <> imported.FixedSentinels.Length ||
                   (declaredFixed.Length = imported.FixedSentinels.Length &&
                    not (List.forall fixedMatches (List.zip declaredFixed imported.FixedSentinels))) then
                    yield defect "Emission.Boundary.Imports.FixedSentinels.Source" key "Fixed native slots differ from the complete original FunctionDescriptor facts."

                yield!
                    need
                        "Emission.Boundary.Imports.Scope"
                        "SourceReadings.ContextHeaders"
                        imported.Scope
                        (revision.SourceReadings.ContextHeaders.ContainsKey imported.Scope)

                yield!
                    need
                        "Emission.Boundary.Imports.Binding"
                        "the import's DeclarationFacts"
                        imported.Binding
                        (revision.Nodes.ContainsKey imported.Binding
                         || imported.DeclarationFacts.ContainsKey imported.Binding)

                for formal, _ in imported.Parameters do
                    yield!
                        need
                            "Emission.Boundary.Imports.Parameters"
                            "the import's SourceTypes"
                            formal
                            (imported.SourceTypes.ContainsKey formal)

                for id in imported.DeclarationPath do
                    yield!
                        need
                            "Emission.Boundary.Imports.DeclarationPath"
                            "the import's DeclarationFacts or its context header"
                            id
                            (revision.Nodes.ContainsKey id
                             || imported.DeclarationFacts.ContainsKey id
                             || revision.SourceReadings.ContextHeaders.ContainsKey id)
            for KeyValue(scope, imports) in boundary.ByScope do
                for id in imports do
                    match boundary.Imports.TryFind id with
                    | Some imported when imported.Scope = scope -> ()
                    | _ -> yield missingRow "Emission.Boundary.ByScope (values)" "Imports with the declared Scope" id
            for loading in Option.toList boundary.Loading do
                let facts = loading.DeclarationFacts
                let fields = loadingFields loading

                if
                    fields |> List.exists (snd >> System.String.IsNullOrWhiteSpace)
                    || System.String.IsNullOrWhiteSpace loading.Selector
                then
                    yield
                        defect
                            "Emission.Boundary.Loading.Provenance"
                            loading.Identity
                            "The selected loading assumption has a blank selector, provenance or policy field."

                let recordMatches =
                    match facts.TryFind loading.Identity, facts.TryFind loading.Binding with
                    | Some record, Some binding when
                        record.Form = "record"
                        && binding.Form = "binding"
                        && binding.Numbers = [ 0I; 0I ]
                        && (if binding.References = [ loading.Identity ] && binding.Children = [ loading.Identity ] then
                                record.Parent = Some loading.Binding
                            else
                                match binding.References, binding.Children with
                                | [ annotation ], [ child ] when annotation = child ->
                                    match facts.TryFind annotation with
                                    | Some value ->
                                        value.Form = "annotation"
                                        && value.Text.IsEmpty
                                        && value.Numbers.IsEmpty
                                        && value.References = [ loading.Identity ]
                                        && value.Children = [ loading.Identity ]
                                        && value.Parent = Some loading.Binding
                                        && record.Parent = Some annotation
                                        && value.SourceType = record.SourceType
                                    | None -> false
                                | _ -> false)
                        && record.Text.Length = fields.Length
                        && record.References = record.Children
                        && record.References.Length = fields.Length
                        && record.Numbers.IsEmpty
                        && (Set.ofList record.Text).Count = fields.Length
                        && record.SourceType = binding.SourceType
                        ->
                        List.zip record.Text record.References
                        |> List.forall (fun (label, node) ->
                            match List.tryFind (fst >> (=) label) fields, facts.TryFind node with
                            | Some(_, value), Some fact ->
                                fact.Form = "string"
                                && fact.Text = [ value ]
                                && fact.Numbers.IsEmpty
                                && fact.References.IsEmpty
                                && fact.Children.IsEmpty
                                && fact.Parent = Some loading.Identity
                            | _ -> false)
                    | _ -> false

                if not recordMatches then
                    yield
                        defect
                            "Emission.Boundary.Loading.Contract"
                            loading.Identity
                            "The selected loading contract differs from its immutable declaration and exact eleven literal fields."

                for id in [ loading.Identity; loading.Binding; loading.Platform; loading.Core ] do
                    yield!
                        need
                            "Emission.Boundary.Loading.DeclarationFacts"
                            "the selected loading/platform/core source declaration facts"
                            id
                            (facts.ContainsKey id)

                if not (Set.isSubset (facts.Keys |> Set.ofSeq) loading.Participants) then
                    yield
                        defect
                            "Emission.Boundary.Loading.Participants"
                            loading.Identity
                            "The loading support omits a current declaration fact."
            for KeyValue(key, entry) in boundary.Entries do
                if key <> entry.Formation then
                    yield defect "Emission.Boundary.Entries.Formation" key "An imported entry is filed under a different actual formation."

                match boundary.Loading, boundary.Imports.TryFind entry.Import with
                | Some loading, Some imported when
                    entry.Loading = loading.Identity
                    && entry.Declaration = imported.Binding
                    && imported.Library = loading.Contract.Library
                    ->
                    let sourceSignature =
                        revision.Nodes.TryFind imported.Binding |> Option.map _.Type

                    let formation = revision.Nodes.TryFind entry.Formation

                    let signatureMatches =
                        match formation, entry.SourceType with
                        | Some node, TypeIdentity.Application(constructor, [ signature ]) ->
                            node.Type = entry.SourceType
                            && constructor.NativeKind = Some NTUKind.NTUfnptr
                            && sourceSignature = Some signature
                        | _ -> false

                    if not signatureMatches then
                        yield
                            defect
                                "Emission.Boundary.Entries.Signature"
                                entry.Formation
                                "The imported function pointer differs from its exact source declaration signature."

                    if
                        not (
                            entry.Transport.Contains entry.Formation
                            && entry.Transport.Contains entry.Operand
                            && entry.Transport.Contains entry.Declaration
                            && (entry.Transport |> Set.forall (transportMember entry))
                        )
                    then
                        yield
                            defect
                                "Emission.Boundary.Entries.Transport"
                                entry.Formation
                                "The imported entry lacks its exact immutable source operand transport."

                    if
                        not (
                            Set.isSubset entry.Transport entry.Participants
                            && Set.isSubset imported.Participants entry.Participants
                            && Set.isSubset loading.Participants entry.Participants
                        )
                    then
                        yield
                            defect
                                "Emission.Boundary.Entries.Participants"
                                entry.Formation
                                "The imported entry omits current import, loading or transport support."
                | _ ->
                    yield
                        defect
                            "Emission.Boundary.Entries.Account"
                            entry.Formation
                            "The imported entry differs from its exact import, original declaration or selected loading account."

                if
                    revision.Codata.FunctionPointers.TryFind entry.Formation
                    <> Some(FunctionPointerPlan.ExternAddress entry.Formation)
                then
                    yield
                        defect
                            "Emission.Boundary.Entries.Plan"
                            entry.Formation
                            "The imported entry lacks its formation-only ExternAddress plan."
            for KeyValue(site, plan) in revision.Codata.FunctionPointers do
                match plan with
                | FunctionPointerPlan.ExternAddress formation when site <> formation || not (boundary.Entries.ContainsKey formation) ->
                    yield
                        defect "Codata.FunctionPointers.ExternAddress" site "An ExternAddress plan lacks its exact actual formation entry."
                | _ -> ()
            for KeyValue(key, call) in boundary.Calls do
                if key <> call.Site then
                    yield defect "Emission.Boundary.Calls.Site" key "A boundary call is filed under a different site."

                match boundary.Imports.TryFind call.Import with
                | None -> yield missingRow "Emission.Boundary.Calls.Import" "Emission.Boundary.Imports" call.Import
                | Some imported ->
                    let optionalProjections =
                        call.Arguments |> List.choose (fun operand ->
                            match operand.OptionalEntry with
                            | Some (BoundaryOptionalEntryChoice.Conditional(_, tagProjection, _, _)) -> Some tagProjection
                            | _ -> None)
                    match call.Entry with
                    | None ->
                        match revision.Nodes.TryFind call.Site with
                        | Some {
                                   Kind = SemanticKind.Application(callee, arguments)
                                   Children = children
                               } when callee = call.Callee &&
                                      arguments = (call.Arguments |> List.map _.Actual) @ call.ErasedUnitArguments &&
                                      children = callee :: arguments @ optionalProjections -> ()
                        | _ ->
                            yield
                                defect
                                    "Emission.Boundary.Calls.Callee"
                                    call.Callee
                                    "The call's callee differs from its live source application's callee."
                    | Some formation ->
                        let actuals = call.Arguments |> List.map _.Actual

                        let sourceCall =
                            match revision.Nodes.TryFind call.Site with
                            | Some {
                                       Kind = SemanticKind.Application(intrinsic, pointer :: arguments)
                                       Children = children
                                   } ->
                                pointer = call.Callee
                                && arguments = actuals @ call.ErasedUnitArguments
                                && children = intrinsic :: pointer :: arguments @ optionalProjections
                                && (revision.Nodes.TryFind intrinsic
                                    |> Option.exists (fun node ->
                                        match node.Kind with
                                        | SemanticKind.Intrinsic {
                                                                     Module = IntrinsicModule.FnPtr
                                                                     Operation = "invoke"
                                                                 } -> true
                                        | _ -> false))
                            | _ -> false

                        match boundary.Entries.TryFind formation with
                        | Some entry when
                            entry.Formation = formation
                            && entry.Import = call.Import
                            && entry.Transport.Contains call.Callee
                            && (call.Callee = entry.Formation || immutableRead entry call.Callee)
                            && sourceCall
                            && (call.Arguments |> List.map (fun operand -> operand.Formal, operand.Abi)) = imported.Parameters
                            && call.Result = imported.Result
                            ->
                            ()
                        | _ ->
                            yield
                                defect
                                    "Emission.Boundary.Calls.Entry"
                                    call.Site
                                    "The indirect call differs from its exact imported entry, source pointer transport or ordered native ABI."

                    yield!
                        need
                            "Emission.Boundary.Calls.Callee"
                            "Nodes (actual callee occurrence)"
                            call.Callee
                            (revision.Nodes.ContainsKey call.Callee)

                    for operand in call.Arguments do
                        if not (imported.Parameters |> List.contains (operand.Formal, operand.Abi)) then
                            yield
                                defect
                                    "Emission.Boundary.Calls.Arguments"
                                    operand.Formal
                                    "A boundary operand differs from its imported formal/ABI account."

                        yield!
                            need
                                "Emission.Boundary.Calls.Arguments"
                                "Nodes (actual operand)"
                                operand.Actual
                                (revision.Nodes.ContainsKey operand.Actual)
            // A runtime borrow requires the source-published snapshot account.
            // The memory owner already checks the exact copy and allocation rows.
            for KeyValue(_, call) in boundary.IntrinsicWrites do
                match boundary.ByteViews.TryFind call.Buffer with
                | Some view when view.StaticOrigins.IsEmpty ->
                    match memory.Operations.TryFind view.ExtentSource with
                    | Some(MemoryWitnessOperation.StringView snapshot) when
                        snapshot.Site = view.ExtentSource
                        && snapshot.Direction = MemoryStringViewDirection.FromBytes
                        ->
                        match memory.ArrayCopies.TryFind snapshot.Snapshot with
                        | Some copy when copy.Allocation.IsNone ->
                            yield
                                missingRow
                                    "Emission.Boundary.ByteViews.SnapshotAllocation"
                                    "the snapshot copy with a stated allocation"
                                    copy.Site
                        | _ -> ()
                    | _ ->
                        yield
                            missingRow
                                "Emission.Boundary.ByteViews.Snapshot"
                                "Emission.Memory.Operations with the exact FromBytes StringView"
                                view.ExtentSource
                | Some _ -> ()
                | None ->
                    yield
                        missingRow
                            "Emission.Boundary.IntrinsicWrites.Buffer"
                            "Emission.Boundary.ByteViews with the exact buffer"
                            call.Buffer
            for KeyValue(_, proofs) in boundary.IntrinsicWriteProofs do
                for proof in proofs do
                    match proof.Body with
                    | ObligationBody.SnapshotBorrowBound(count, snapshotId, copyId, allocationId, minimum, maximum, elementBytes, allocationCapacity) ->
                        let part = "Emission.Boundary.IntrinsicWriteProofs.SnapshotBorrowBound"
                        let linked =
                            match boundary.IntrinsicWrites.TryFind proof.Site,
                                  memory.Operations.TryFind snapshotId,
                                  memory.ArrayCopies.TryFind copyId,
                                  memory.Operations.TryFind allocationId,
                                  revision.Emission.Numeric.Values.TryFind count with
                            | Some call, Some(MemoryWitnessOperation.StringView snapshot), Some copy,
                              Some(MemoryWitnessOperation.ArrayAllocation allocation), Some carrier ->
                                let operand = copy.CountOperand
                                let binding =
                                    match revision.Nodes.TryFind operand.Binding,
                                          revision.SourceReadings.BindingUses.TryFind operand.Reference with
                                    | Some { Kind = SemanticKind.Binding(_, false, _, _); Children = [actual] }, Some useRow ->
                                        actual = operand.Actual && useRow.Binding = operand.Binding &&
                                        useRow.Class = SourceBindingClass.ImmutableValue
                                    | _ -> false
                                let extent =
                                    match boundary.ByteViews.TryFind call.Buffer, boundary.StringExtents.TryFind count with
                                    | Some view, Some extent ->
                                        view.StaticOrigins.IsEmpty && extent.StaticOrigins.IsEmpty &&
                                        view.ExtentSource = snapshotId && extent.ExtentSource = snapshotId && extent.Site = count
                                    | _ -> false
                                minimum < maximum && proof.Ordinal = 1 && call.Count = count && extent && binding &&
                                snapshot.Site = snapshotId && snapshot.Direction = MemoryStringViewDirection.FromBytes &&
                                snapshot.Snapshot = copyId && snapshot.Extent = copy.CountCarrier &&
                                copy.Site = copyId && copy.Count = operand.Actual && copy.CountCarrier.Site = operand.Actual &&
                                copy.Allocation = Some allocationId && allocation.Site = allocationId &&
                                allocation.Count = operand.Reference && allocation.CountCarrier.Site = operand.Reference &&
                                carrier.Site = count && carrier.Range = ValueRange.Bounded(minimum, maximum) &&
                                snapshot.Extent.Range = carrier.Range && allocation.CountCarrier.Range = carrier.Range &&
                                0I <= allocation.MinimumCount && allocation.MinimumCount <= allocation.MaximumCount &&
                                elementBytes = bigint allocation.ElementBytes &&
                                allocationCapacity = allocation.MaximumCount * bigint allocation.ElementBytes &&
                                not copy.Requirements.IsEmpty &&
                                (SnapshotBorrowProof.ofBounds count snapshotId copyId allocationId minimum maximum elementBytes allocationCapacity |> Result.isOk)
                            | _ -> false
                        if not linked then
                            yield defect part proof.Site "The runtime borrow claim differs from its exact count, snapshot, copy or bound-operand allocation account."
                    | _ -> ()
                    match revision.CurrentClaims.TryFind proof.Obligation with
                    | Some claim when claim.Body = proof.Body -> ()
                    | _ ->
                        yield
                            missingRow
                                "Emission.Boundary.IntrinsicWriteProofs (values)"
                                "CurrentClaims with the exact proof body"
                                proof.Obligation
            for KeyValue(key, imported) in boundary.IntrinsicWriteImports do
                if key <> imported.Identity then
                    yield
                        defect
                            "Emission.Boundary.IntrinsicWriteImports.Identity"
                            key
                            "An intrinsic import is filed under a different identity."

                yield!
                    need
                        "Emission.Boundary.IntrinsicWriteImports.Scope"
                        "SourceReadings.ContextHeaders"
                        imported.Scope
                        (revision.SourceReadings.ContextHeaders.ContainsKey imported.Scope)
        ]

    /// Source-authored artifact correspondence is data. These comparisons do
    /// not infer scope, admit residence, or establish an arithmetic proposition.
    let private artifactAccounts (revision: Revision) : IntegrityViolation list =
        let storage = revision.Emission.Storage
        let callable = revision.Emission.Callable
        let prefix = "Emission.Storage."
        let fail table field id reason = defect (prefix + table + "." + field) id reason
        let need table field id present reason = if present then [] else [fail table field id reason]
        let vector table claim (participants: Participant list) =
            need table "Participants" claim
                (revision.ObligationSources.TryFind claim = Some [List.map (fun (p: Participant) -> p.Node) participants])
                "The current claim's grouped sources differ from its complete ordered participant vector."
        let group role owner (participants: Participant list) =
            participants |> List.filter (fun p -> p.Group = owner && p.Role = role)
        let exactAt table field owner role ordinal expected participants =
            need table field owner
                (group role owner participants = [{Node = expected; Role = role; Ordinal = ordinal; Group = owner}])
                "The participant role differs from its exact source identity, group or ordinal."
        let exact table field owner role expected participants = exactAt table field owner role 0 expected participants
        let indexed table field owner role expected participants =
            let stated = group role owner participants
            let current = expected |> List.mapi (fun ordinal node -> {Node = node; Role = role; Ordinal = ordinal; Group = owner})
            need table field owner (stated = current)
                "The ordered participant role differs from its source vector, including multiplicity."
        let body table field id predicate =
            need table field id (revision.Nodes.TryFind id |> Option.exists (fun node -> predicate node.Kind))
                "The account lacks its exact current executable operation."
        let resultParticipants (row: EnvironmentFactoryResultAccount) : Participant list =
            [ParticipantRole.EnvironmentCall, row.Call; ParticipantRole.EnvironmentFactory, row.Factory
             ParticipantRole.EnvironmentConstructor, row.Constructor; ParticipantRole.EnvironmentFormal, row.Formal
             ParticipantRole.EnvironmentAllocation, row.Allocation; ParticipantRole.EnvironmentDestination, row.Destination]
            |> List.map (fun (role, node) -> {Node = node; Role = role; Ordinal = row.Ordinal; Group = row.Call})
        let initialization table binding initializer =
            match storage.Startup with
            | Some startup when startup.ValueBindings.Contains binding ->
                startup.Initializers |> List.filter (fun row -> row.Binding = binding && row.Initializer = initializer)
                |> function
                   | [_] -> []
                   | _ -> [fail table "Initializer" binding "The account has no unique matching current startup initializer."]
            | _ -> [fail table "Binding" binding "The account's binding lacks current startup value authority."]
        [ for KeyValue(key, row) in storage.EnvironmentReservations do
              let table = "EnvironmentReservations"
              if key <> row.Claim then yield fail table "Claim" key "The reservation is filed under a different claim identity."
              match revision.CurrentClaims.TryFind row.Claim with
              | Some claim when claim.Kind = "environment-storage-reservation" ->
                  match claim.Body with
                  | ObligationBody.EnvironmentStorageReservation _ -> ()
                  | _ -> yield fail table "Claim" row.Claim "The current claim has a different obligation body family."
              | _ -> yield fail table "Claim" row.Claim "The reservation has no matching current claim family."
              yield! vector table row.Claim row.Participants
              yield! exact table "Allocation" row.Allocation ParticipantRole.EnvironmentAllocation row.Allocation row.Participants
              yield! exact table "Binding" row.Allocation ParticipantRole.EnvironmentBinding row.Binding row.Participants
              yield! exact table "Initializer" row.Allocation ParticipantRole.EnvironmentInitializer row.Initializer row.Participants
              yield! body table "Allocation" row.Allocation (function SemanticKind.EnvironmentAllocate _ | SemanticKind.EnvironmentCreate _ -> true | _ -> false)
              yield! need table "Initializer" row.Initializer (revision.Nodes.ContainsKey row.Initializer)
                  "The reservation initializer has no current executable body."
              let baseParticipants = row.Participants |> List.filter (fun p -> p.Group = row.Allocation)
              let allowed =
                  Set.ofList [ParticipantRole.EnvironmentAllocation; ParticipantRole.EnvironmentBinding; ParticipantRole.EnvironmentInitializer
                              ParticipantRole.EnvironmentOwner; ParticipantRole.EnvironmentImplementation; ParticipantRole.EnvironmentConstructor
                              ParticipantRole.EnvironmentFormal; ParticipantRole.EnvironmentLayoutProof; ParticipantRole.EnvironmentSpace
                              ParticipantRole.EnvironmentAuthorityInput; ParticipantRole.EnvironmentDeclarationInput]
              for p in baseParticipants do
                  if p.Ordinal < 0 || not (allowed.Contains p.Role) then
                      yield fail table "Participants" row.Claim "A reservation participant has an invalid source role or negative ordinal."
              let roles = baseParticipants |> List.map _.Role
              let orderedRoles = allowed |> Set.toList
              let rank role =
                  [ParticipantRole.EnvironmentAllocation; ParticipantRole.EnvironmentBinding; ParticipantRole.EnvironmentInitializer
                   ParticipantRole.EnvironmentOwner; ParticipantRole.EnvironmentImplementation; ParticipantRole.EnvironmentConstructor
                   ParticipantRole.EnvironmentFormal; ParticipantRole.EnvironmentLayoutProof; ParticipantRole.EnvironmentSpace
                   ParticipantRole.EnvironmentAuthorityInput; ParticipantRole.EnvironmentDeclarationInput]
                  |> List.tryFindIndex ((=) role) |> Option.defaultValue orderedRoles.Length
              if roles <> (roles |> List.sortBy rank) then
                  yield fail table "Participants" row.Claim "The reservation's source roles are not in their authored order."
              for role in [ParticipantRole.EnvironmentOwner; ParticipantRole.EnvironmentImplementation; ParticipantRole.EnvironmentConstructor
                           ParticipantRole.EnvironmentFormal; ParticipantRole.EnvironmentSpace] do
                  match group role row.Allocation row.Participants with
                  | [] | [{Ordinal = 0}] -> ()
                  | _ -> yield fail table "Participants" row.Claim "A singleton allocation role has repeated occurrences or a nonzero ordinal."
              for role in [ParticipantRole.EnvironmentLayoutProof; ParticipantRole.EnvironmentAuthorityInput; ParticipantRole.EnvironmentDeclarationInput] do
                  let stated = group role row.Allocation row.Participants
                  if List.map (fun (p: Participant) -> p.Ordinal) stated <> [0 .. stated.Length - 1] then
                      yield fail table "Participants" row.Claim "An ordered allocation role has noncontiguous or reordered source ordinals."
              let calls = row.Participants |> List.filter (fun p -> p.Group <> row.Allocation) |> List.groupBy _.Group
              for call, participants in calls do
                  match storage.EnvironmentFactoryResults.TryFind call with
                  | Some result when result.Allocation = row.Allocation && participants = resultParticipants result -> ()
                  | _ -> yield fail table "Participants" row.Claim "A factory-call participant group differs from its exact current result account."
              let expectedCalls = storage.EnvironmentFactoryResults |> Map.toList |> List.filter (fun (_, result) -> result.Allocation = row.Allocation) |> List.map fst |> Set.ofList
              if (calls |> List.map fst |> Set.ofList) <> expectedCalls then
                  yield fail table "Participants" row.Claim "The reservation omits or adds a current factory-result call group."
          for KeyValue(key, row) in storage.EnvironmentFactoryResults do
              let table = "EnvironmentFactoryResults"
              if key <> row.Call then yield fail table "Call" key "The factory result is filed under a different actual call identity."
              if row.Ordinal < 0 then yield fail table "Ordinal" row.Call "The source result occurrence ordinal is negative."
              yield! body table "Call" row.Call (function SemanticKind.Application _ -> true | _ -> false)
              yield! body table "Allocation" row.Allocation (function SemanticKind.EnvironmentAllocate _ -> true | _ -> false)
              yield! need table "Destination" row.Destination (revision.Nodes.ContainsKey row.Destination)
                  "The realized destination lacks its current executable occurrence."
              match callable.Calls.TryFind row.Call with
              | Some call when call.Site = row.Call && call.Implementation = row.Factory ->
                  let parameters = call.Parameters |> List.map (fun (_, _, formal) -> formal)
                  let pairs = List.zip (parameters |> List.truncate call.Arguments.Length) (call.Arguments |> List.truncate parameters.Length)
                  if parameters.Length <> call.Arguments.Length || (pairs |> List.filter (fun (formal, _) -> formal = row.Formal)) <> [row.Formal, row.Destination] then
                      yield fail table "Formal" row.Call "The factory's exact formal/actual pair differs from the realized destination."
              | _ -> yield fail table "Factory" row.Call "The actual call lacks the exact realized factory implementation."
              yield! need table "Formal" row.Constructor
                  (revision.Codata.EnvironmentDestinations.TryFind row.Constructor = Some row.Formal)
                  "The constructor destination differs from the factory-result formal."
          for KeyValue(key, row) in storage.EnvironmentResidences do
              let table = "EnvironmentResidences"
              if key <> row.Allocation then yield fail table "Allocation" key "The residence is filed under a different allocation identity."
              match storage.EnvironmentReservations.TryFind row.ReservationClaim with
              | Some reservation when reservation.Claim = row.ReservationClaim && reservation.Allocation = row.Allocation && reservation.Binding = row.Binding ->
                  yield! exact table "Owner" row.Allocation ParticipantRole.EnvironmentOwner row.Owner reservation.Participants
                  yield! exact table "Implementation" row.Allocation ParticipantRole.EnvironmentImplementation row.Implementation reservation.Participants
                  yield! exact table "Formal" row.Allocation ParticipantRole.EnvironmentFormal row.Formal reservation.Participants
                  yield! indexed table "LayoutClaims" row.Allocation ParticipantRole.EnvironmentLayoutProof row.LayoutClaims reservation.Participants
                  yield! indexed table "AuthorityInputs" row.Allocation ParticipantRole.EnvironmentAuthorityInput row.AuthorityInputs reservation.Participants
                  yield! indexed table "DeclarationInputs" row.Allocation ParticipantRole.EnvironmentDeclarationInput row.DeclarationInputs reservation.Participants
                  yield! initialization table row.Binding reservation.Initializer
                  match storage.ProgramStorage.Entries.TryFind(ProgramStorageIdentity.Allocation row.Allocation), revision.CurrentClaims.TryFind row.ReservationClaim with
                  | Some entry, Some claim ->
                      if entry.Identity <> ProgramStorageIdentity.Allocation row.Allocation || entry.Shape <> ProgramStorageShape.Bytes then
                          yield fail table "Allocation" row.Allocation "The admitted allocation lacks its exact byte storage entry."
                      yield! exact table "Space" row.Allocation ParticipantRole.EnvironmentSpace entry.SpaceNode reservation.Participants
                      if claim.Body <> ObligationBody.EnvironmentStorageReservation(Some entry.Bytes, Some entry.Alignment, Some entry.Space.Capacity, Some entry.Space.Alignment, Some entry.Space.Granularity) then
                          yield fail table "ReservationClaim" row.ReservationClaim "The admitted reservation formula differs from its exact storage extent, alignment or declared space."
                      match revision.Codata.EnvironmentLayouts.TryFind row.Owner with
                      | Some layout when layout.Owner = row.Owner && layout.Implementation = row.Implementation && layout.Formal = row.Formal && layout.Obligations = row.LayoutClaims && layout.Bytes = entry.Bytes && layout.Alignment = entry.Alignment -> ()
                      | _ -> yield fail table "Owner" row.Owner "The admitted residence differs from its exact current environment layout."
                  | _ -> yield fail table "ReservationClaim" row.ReservationClaim "The admitted residence lacks its exact current storage entry and claim."
              | _ -> yield fail table "ReservationClaim" row.ReservationClaim "The admitted residence lacks its exact reservation account."
              match callable.ProgramInstances.TryFind row.Binding with
              | Some instance when instance.Allocation = Some row.Allocation && instance.Carrier.Implementation = row.Implementation &&
                                   instance.Carrier.Environment = Some {Owner = row.Owner; Formal = row.Formal} && instance.Participants.Contains row.Allocation -> ()
              | _ -> yield fail table "Binding" row.Binding "The residence differs from its exact initialized program instance."
              yield! body table "Allocation" row.Allocation (function SemanticKind.EnvironmentAllocate owner | SemanticKind.EnvironmentCreate(owner, _) -> owner = row.Owner | _ -> false)
              yield! need table "ProgramInitializationOrders" row.Binding (storage.ProgramInitializationOrders.ContainsKey row.Binding)
                  "The admitted residence lacks a current initialization order account."
              match storage.EnvironmentReservations.TryFind row.ReservationClaim with
              | Some reservation when List.tryHead row.BindingPath = Some row.Allocation && List.contains reservation.Initializer row.BindingPath -> ()
              | _ -> yield fail table "BindingPath" row.Binding "The source residence path omits its allocation or exact initializer."
          for KeyValue(key, row) in storage.ProgramInitializationOrders do
              let table = "ProgramInitializationOrders"
              if key <> row.Binding then yield fail table "Binding" key "The order account is filed under a different binding identity."
              yield! vector table row.Claim row.Participants
              yield! exact table "Binding" row.Binding ParticipantRole.InitializationBinding row.Binding row.Participants
              match revision.CurrentClaims.TryFind row.Claim, storage.Startup with
              | Some claim, Some startup when claim.Kind = "program-initialization-order" && startup.ValueBindings.Contains row.Binding ->
                  match startup.Initializers |> List.filter (fun initializer -> initializer.Binding = row.Binding) with
                  | [initializer] ->
                      yield! exactAt table "Initializer" row.Binding ParticipantRole.InitializationValue initializer.Ordinal initializer.Initializer row.Participants
                      yield! exactAt table "Spine" row.Binding ParticipantRole.InitializationSpine initializer.Ordinal startup.Spine row.Participants
                      yield! exactAt table "Entry" row.Binding ParticipantRole.InitializationEntry initializer.Ordinal startup.EntryLambda row.Participants
                      let initial =
                          [{Node = row.Binding; Role = ParticipantRole.InitializationBinding; Ordinal = 0; Group = row.Binding}
                           {Node = startup.EntryLambda; Role = ParticipantRole.InitializationEntry; Ordinal = initializer.Ordinal; Group = row.Binding}
                           {Node = startup.Spine; Role = ParticipantRole.InitializationSpine; Ordinal = initializer.Ordinal; Group = row.Binding}
                           {Node = initializer.Initializer; Role = ParticipantRole.InitializationValue; Ordinal = initializer.Ordinal; Group = row.Binding}]
                      if List.truncate 4 row.Participants <> initial then
                          yield fail table "Participants" row.Claim "The initial source reading roles are not in their authored order."
                      let phases = row.Participants |> List.filter (fun p -> p.Role = ParticipantRole.InitializationPhase)
                      if claim.Body <> ObligationBody.ProgramInitializationOrder(initializer.Ordinal, startup.Initializers.Length, List.map (fun (p: Participant) -> p.Ordinal) phases) then
                          yield fail table "Claim" row.Claim "The current order formula differs from its exact startup ordinal, count or complete ordered phases."
                      for phase in phases do
                          let root = if phase.Ordinal = startup.Initializers.Length then Some startup.EntryCall else startup.Initializers |> List.tryFind (fun i -> i.Ordinal = phase.Ordinal) |> Option.map _.Binding
                          if root <> Some phase.Node then yield fail table "Participants" row.Claim "An initialization phase names a different current startup root."
                  | _ -> yield fail table "Binding" row.Binding "The order account lacks one exact current startup initializer."
              | _ -> yield fail table "Claim" row.Claim "The order account lacks its current claim family or startup value authority."
              for p in row.Participants do
                  if p.Ordinal < 0 then yield fail table "Participants" row.Claim "An initialization participant has a negative source ordinal."
                  match p.Role with
                  | ParticipantRole.InitializationBinding | ParticipantRole.InitializationValue | ParticipantRole.InitializationSpine
                  | ParticipantRole.InitializationEntry | ParticipantRole.InitializationUse | ParticipantRole.InitializationScope
                  | ParticipantRole.InitializationParent | ParticipantRole.InitializationPhase | ParticipantRole.InitializationCaller
                  | ParticipantRole.InitializationCallee | ParticipantRole.InitializationPremise -> ()
                  | _ -> yield fail table "Participants" row.Claim "The initialization account contains a participant of a different source family."
                  if p.Role = ParticipantRole.InitializationUse then
                      yield! need table "Participants" p.Node (revision.Nodes.ContainsKey p.Node)
                          "An actual initialization use has no current executable occurrence."
                      match revision.SourceReadings.BindingUses.TryFind p.Node with
                      | Some bindingUse when bindingUse.Binding <> row.Binding -> yield fail table "Participants" p.Node "An initialization read names a different current binding."
                      | _ -> ()
          for KeyValue(binding, instance) in callable.ProgramInstances do
              yield! need "ProgramInitializationOrders" "Binding" binding (storage.ProgramInitializationOrders.ContainsKey binding)
                  "An initialized callable instance lacks its current order account."
              for allocation in Option.toList instance.Allocation do
                  yield! need "EnvironmentResidences" "Allocation" allocation
                      (storage.EnvironmentResidences.TryFind allocation |> Option.exists (fun residence ->
                          residence.Allocation = allocation && residence.Implementation = instance.Carrier.Implementation &&
                          instance.Carrier.Environment = Some {Owner = residence.Owner; Formal = residence.Formal} &&
                          instance.Participants.Contains residence.Binding && instance.Participants.Contains allocation))
                      "An initialized callable instance lacks the exact source-admitted residence for its allocation." ]

    /// Exhaustive generated positions retain an explicit role. A typed fact can
    /// justify only the role it declares; it is never added to a universal set of
    /// resident identities. Mixed nested rows are checked separately above.
    let private roleAbsent (revision: Revision) =
        let source = revision.SourceReadings
        let callable = revision.Emission.Callable
        let body id = revision.Nodes.ContainsKey id
        let binding id = source.BindingUses |> Map.exists (fun _ bindingUse -> bindingUse.Binding = id)
        let signature id =
            callable.SignatureData |> Map.exists (fun _ ids -> ids.Contains id) ||
            callable.Declarations |> Map.exists (fun _ row -> row.Result = id || row.Parameters |> List.exists (fun (_, _, formal) -> formal = id))
        let moduleUnit id =
            source.ContextHeaders.TryFind id |> Option.exists (fun header -> header.Identity = id && header.Ports.ContainsKey OccurrencePort.ModuleDeclaration) &&
            callable.UnitNodes.Contains id && callable.ClosedData.Contains id &&
            callable.ValueShapes.TryFind id = Some(CallableValueShape.Data id) && callable.AliasTargets.TryFind id = Some id &&
            revision.Emission.Numeric.OccurrenceRepresentations.TryFind id = Some(Ok(ValueRepresentation.Scalar SettledSlot.Unit)) &&
            (match revision.Emission.Numeric.SourceTypes.TryFind id with
             | Some(TypeIdentity.Application(constructor, [])) -> constructor.NativeKind = Some NTUKind.NTUunit
             | _ -> false)
        let boundary = revision.Emission.Boundary
        let absenceFact id =
            (boundary.CallbackAbsences.Values |> Seq.exists(fun row->absenceAccountCurrent boundary row && row.DeclarationFacts.ContainsKey id)) ||
            (boundary.BufferAbsences.Values |> Seq.exists(fun row->bufferAbsenceAccountCurrent boundary row && row.DeclarationFacts.ContainsKey id))
        let retirementReference absent id =
            revision.CurrentClaims.Values |> Seq.exists(fun claim ->
                let owned =
                    match claim.Body with
                    | ObligationBody.OptionalEntryArgumentConversion model when not absent -> Some(model.Actual,model.ResultRetirement)
                    | ObligationBody.OptionalEntryAbsenceArgumentConversion model when absent -> Some(model.Actual,model.ResultRetirement)
                    | _ -> None
                owned |> Option.exists(fun (actual,held) ->
                    match held,callable.AggregateDependencies.TryFind actual with
                    | Some retirement,Some account ->
                        List.contains id (retirement.Caller::retirement.Construction::retirement.Uses) &&
                        (account.Values |> List.exists(fun row->row.Operation=CallableAggregateOperation.Result && row.Occurrence=retirement.Application && row.ResultRetirement=Some(Ok retirement))) &&
                        (account.Participants |> List.exists(fun part->part.Node=id && part.Role=ParticipantRole.Source)) &&
                        (account.Sources |> List.exists(fun source->source.Node=id))
                    | _ -> false))
        let declarationFact id = (boundary.Imports |> Map.exists (fun _ imported -> imported.DeclarationFacts.ContainsKey id)) || absenceFact id
        let boundaryType id = boundary.Imports |> Map.exists (fun _ imported -> imported.SourceTypes.ContainsKey id)
        let loadingFact id = boundary.Loading |> Option.exists (fun loading -> loading.DeclarationFacts.ContainsKey id)
        let loadingSupport id = body id || loadingFact id || source.ContextHeaders.ContainsKey id
        let entryDeclaration id = boundary.Entries |> Map.exists (fun _ entry ->
            entry.Declaration = id && (boundary.Imports.TryFind entry.Import |> Option.exists (fun imported ->
                imported.Binding = id && (body id || imported.DeclarationFacts.ContainsKey id))))
        let entryLoading id = boundary.Entries |> Map.exists (fun _ entry ->
            entry.Loading = id && (boundary.Loading |> Option.exists (fun loading -> loading.Identity = id && loadingFact id)))
        let entrySupport id = body id || loadingFact id || declarationFact id || boundaryType id
        let resourceDeclaration id = boundary.ResourceDeclarations.ContainsKey id
        let resourceFact declaration id =
            boundary.ResourceDeclarations.TryFind declaration
            |> Option.exists (fun row -> row.DeclarationFacts.ContainsKey id)
        let resourceCore id =
            boundary.ResourceEvidence
            |> Option.exists (fun evidence -> evidence.Core = id && evidence.Premises.ContainsKey id)
        let resourceProvenanceReference (evidence: BoundaryResourceEvidence) id =
            evidence.Premises |> Map.exists (fun owner premise ->
                match CallableAggregateIntegrity.lexicalMembers premise.Shape with
                | Some members when List.contains id members -> true
                | _ ->
                    match CallableAggregateIntegrity.immutableBindingInitializer premise.Shape, premise.Shape.Parent with
                    | Some(false, child), Some scope when child = id && premise.Shape.References = premise.Shape.Children ->
                        evidence.Premises.TryFind scope
                        |> Option.bind (fun parent -> CallableAggregateIntegrity.lexicalMembers parent.Shape)
                        |> Option.exists (fun members -> (members |> List.filter ((=) owner)).Length = 1)
                    | _ -> false)
        let resourceClaim kind id =
            revision.CurrentClaims.TryFind id |> Option.exists (fun claim ->
                claim.Kind = kind &&
                match claim.Body with
                | ObligationBody.ResourceConversion _ -> kind = "foreign-resource-nullable-conversion"
                | ObligationBody.ResourceCleanup _ -> kind = "foreign-resource-cleanup"
                | _ -> false)
        let resourceConversionRole (model: ResourceConversionModel) id =
            let metadata =
                [ model.Declaration, resourceDeclaration model.Declaration
                  model.Import, boundary.Imports.ContainsKey model.Import
                  model.Core, resourceCore model.Core ]
                |> List.filter (fst >> (=) id)
            if metadata.IsEmpty then body id else metadata |> List.forall snd
        let resourceCleanupRole (model: ResourceCleanupModel) id =
            let metadata =
                [ model.Release, resourceFact model.Declaration model.Release
                  model.Conversion, resourceClaim "foreign-resource-nullable-conversion" model.Conversion ]
                @ (model.Points |> List.collect (fun point ->
                    match point.Event with
                    | Some(ResourceFlowEvent.Release(actual, declaration)) ->
                        let current =
                            boundary.Calls.TryFind point.Site |> Option.exists (fun call ->
                                match call.Resource, call.Arguments, boundary.Imports.TryFind call.Import with
                                | Some(BoundaryResourceUse.ReleaseOwned useAccount), [operand], Some imported ->
                                    call.Site = point.Site && operand.Actual = actual &&
                                    imported.Identity = call.Import && imported.Binding = declaration &&
                                    imported.DeclarationFacts.ContainsKey declaration &&
                                    useAccount.Acquisition = model.Acquisition && useAccount.Declaration = model.Declaration &&
                                    (revision.CurrentClaims.TryFind useAccount.Cleanup |> Option.exists (fun claim ->
                                        claim.Body = ObligationBody.ResourceCleanup model))
                                | _ -> false)
                        [declaration, current]
                    | _ -> []))
                |> List.filter (fst >> (=) id)
            (if metadata.IsEmpty then true else metadata |> List.forall snd) &&
            (if not metadata.IsEmpty && id <> model.ConversionModel.Declaration && id <> model.ConversionModel.Import && id <> model.ConversionModel.Core then
                 true
             else resourceConversionRole model.ConversionModel id)
        let resourceBodyRole cleanup id =
            revision.CurrentClaims.Values |> Seq.exists (fun claim ->
                match claim.Body with
                | ObligationBody.ResourceConversion model when not cleanup -> resourceConversionRole model id
                | ObligationBody.ResourceCleanup model when cleanup -> resourceCleanupRole model id
                | _ -> false)
        let resourceUseRole (useAccount: BoundaryResourceUse) id =
            match useAccount with
            | BoundaryResourceUse.AcquireNullable row ->
                (id = row.Declaration && resourceDeclaration id) ||
                (id = row.Conversion && resourceClaim "foreign-resource-nullable-conversion" id) ||
                (id = row.Cleanup && resourceClaim "foreign-resource-cleanup" id)
            | BoundaryResourceUse.ReleaseOwned row ->
                (id = row.Declaration && resourceDeclaration id) ||
                (id = row.Acquisition && body id) ||
                (id = row.Cleanup && resourceClaim "foreign-resource-cleanup" id)
        let resourceAccessSupport (row: BoundaryResourceAccess) id =
            body id || resourceFact row.Declaration id || resourceCore id ||
            (id = row.Cleanup && resourceClaim "foreign-resource-cleanup" id) ||
            (boundary.Calls.TryFind row.Acquisition |> Option.exists (fun call ->
                match call.Resource with
                | Some(BoundaryResourceUse.AcquireNullable acquisition) ->
                    acquisition.Declaration = row.Declaration && acquisition.Conversion = id &&
                    resourceClaim "foreign-resource-nullable-conversion" id
                | _ -> false))
        let foreignBodyFact id =
            revision.CurrentClaims
            |> Map.exists (fun _ claim ->
                match claim.Body with
                | ObligationBody.ForeignResultCoverage model -> foreignClaimFact revision model id
                | _ -> false)

        let declarationType id =
            boundary.Imports |> Map.exists(fun _ imported ->
                imported.DeclarationFacts.TryFind id |> Option.exists(fun fact ->
                    revision.Emission.Numeric.SourceTypes.TryFind id = Some fact.SourceType &&
                    revision.Emission.Numeric.OccurrenceRepresentations.ContainsKey id &&
                    callable.ValueShapes.TryFind id = Some(CallableValueShape.Data id) &&
                    callable.AliasTargets.TryFind id = Some id && callable.ClosedData.Contains id))
        let referencedData id =
            let reader owner = body owner || binding owner || signature owner
            let referenced =
                callable.ValueShapes |> Map.exists(fun owner shape -> owner <> id && reader owner && shape = CallableValueShape.Data id) ||
                callable.AliasTargets |> Map.exists(fun owner target -> owner <> id && reader owner && target = id)
            referenced && callable.ValueShapes.TryFind id = Some(CallableValueShape.Data id) &&
            callable.AliasTargets.TryFind id = Some id && callable.ClosedData.Contains id &&
            revision.Emission.Numeric.SourceTypes.ContainsKey id &&
            (match revision.Emission.Numeric.OccurrenceRepresentations.TryFind id with Some(Ok _) -> true | _ -> false)
        let typeFact id =
            body id || binding id || signature id || moduleUnit id || declarationType id || referencedData id
        let implementation id = callable.Symbols.ContainsKey id
        let explicitParts =
            Set.ofList [ "Nodes.Kind"; "Nodes.Children"; "Nodes.Parent"; "Codata.WitnessSegmentation.Regions"
                         "CurrentClaims"; "ObligationSources"; "ObligationSources (values)"
                         "Emission.Storage.Lazies.Layout"; "Edges.Sources"; "Edges.Target"; "Edges.Role"
                         "Emission.Numeric.Operations.Operands"; "Emission.Numeric.Operations.Result"
                         "Emission.Numeric.Operations.ResultAdaptation"; "Emission.Numeric.IndexTransports.Carrier"
                         "Emission.Memory.Operations (values)"; "Emission.Memory.ArrayCopies.CountCarrier"
                         "Emission.Memory.ArrayCopies.Read"; "Emission.Memory.ArrayCopies.Write"; "Emission.Memory.ArrayCopies.Requirements"
                         "Codata.ProgramStorage.Entries.SpaceNode"; "Codata.ProgramStorage.Reservations"
                         "Emission.Storage.ProgramStorage.Entries.SpaceNode"; "Emission.Storage.ProgramStorage.Reservations"
                         "Emission.Spatial.Kernels.Steps"; "Emission.Spatial.Kernels.Ingress"; "Emission.Spatial.Kernels.Target"
                         "Emission.Spatial.Kernels.MetadataOnly"; "Emission.Spatial.Hardware.MetadataOnly"; "Emission.Spatial.MetadataOnly"
                         "Emission.Spatial.Hardware.InputPorts"; "Emission.Spatial.Hardware.OutputPorts"
                         "Emission.Spatial.Hardware.ResetFields"; "Emission.Spatial.Hardware.ClockDeclaration"
                         "Emission.Spatial.Hardware.ClockReference"
                         "Emission.Spatial.Hardware.ResetDeclaration"; "Emission.Spatial.Hardware.ClockPath"
                         "Emission.Storage.Startup.Initializers"
                         // callableRows checks these complete embedded rows
                         // against their canonical carriers and exact contracts.
                         "Emission.Callable.ProgramInstances.Carrier"
                         "Emission.Callable.MutableStorage.AlternativeCarriers"
                         "Codata.MutableCallableStorage.AlternativeCarriers"
                         "Emission.Boundary.IntrinsicWriteImports.Scope"
                         "Emission.Boundary.Calls.Arguments"; "Emission.Boundary.IntrinsicWriteProofs (values)"
                         "Emission.Numeric.ForeignResultUses.Claims"
                         "Emission.Boundary.Imports.DeclarationFacts"
                         "Emission.Boundary.Loading.DeclarationFacts" ]
        let supportParts =
            Set.ofList [ "Emission.Callable.Supports (values)"; "Emission.Callable.Declarations.Participants"
                         "Emission.Callable.Calls.Participants"; "Emission.Callable.ProgramInstances.Participants"
                         "Codata.SequenceFamilies.Participants"; "Codata.ProgramStorage.Entries.Participants"
                         "Emission.Storage.ProgramStorage.Entries.Participants"; "Emission.Storage.SequencePrograms.Participants"
                         "Emission.Storage.Requirements.Participants"; "Emission.Boundary.Imports.Participants"
                         "Emission.Boundary.Calls.Participants"; "Emission.Boundary.ByteViews.Participants"
                         "Emission.Boundary.StringExtents.Participants"; "Emission.Boundary.IntrinsicWriteImports.Participants"
                         "Emission.Boundary.IntrinsicWrites.Participants"; "Emission.Numeric.Values.Participants"
                         "Emission.Numeric.Operations.Participants"; "Emission.Numeric.IndexTransports.Participants"
                         "Emission.Numeric.ForeignResultUses.Participants"
                         "Emission.Memory.ArrayCopies.Participants"; "Emission.Spatial.Hardware.Participants"
                         "Emission.Spatial.Kernels.Participants"; "Codata.CallableBranches.Observations.Participants"
                         "Emission.Callable.Branches.Observations.Participants"
                         "Emission.Storage.EnvironmentReservations.Participants"
                         "Emission.Storage.ProgramInitializationOrders.Participants"
                         "Emission.Storage.EnvironmentResidences.AuthorityInputs"
                         "Emission.Storage.EnvironmentResidences.BindingPath"
                         "Emission.Storage.EnvironmentResidences.DeclarationInputs"
                         "Emission.Boundary.Loading.Participants"; "Emission.Boundary.Entries.Participants"
                         "Codata.AsyncFormations.Participants"; "Codata.AsyncActivations.Participants"
                         "Codata.AsyncSuspensions.Participants"; "Codata.AsyncOrchestrations.Participants"
                         "Codata.RegionAllocations.Participants"; "Codata.RegionCallPassings.Participants"
                         "Codata.RegionCopyEndpoints.Participants" ]
        let role (part: string) (id: NodeId) =
            // These mixed row/source identities are checked with their typed
            // roles by callableAggregates. Row identity is not a runtime body.
            let aggregatePart =
                ["Emission.Callable.Aggregate"; "Codata.CallableAggregate";
                 "Emission.Callable.Contracts"; "Codata.CallableContracts"]
                |> List.exists (fun prefix -> part.StartsWith(prefix, System.StringComparison.Ordinal))
            let inactivityPart = part.StartsWith("Emission.Ordinary.Inactivity", System.StringComparison.Ordinal)
            if explicitParts.Contains part || supportParts.Contains part || aggregatePart || inactivityPart || part.StartsWith("SourceReadings.", System.StringComparison.Ordinal) then true
            else
                match part with
                | part when part.StartsWith("Emission.Boundary.WritableBufferUses",System.StringComparison.Ordinal) ->
                    boundary.WritableBufferUses.Values |> Seq.exists(fun row -> row.Participants.Contains id || row.Call=id)
                | "Emission.Boundary.WritableBufferDeclarations.DeclarationFacts" ->
                    boundary.WritableBufferDeclarations.Values |> Seq.exists(fun row ->
                        row.DeclarationFacts.ContainsKey id || boundaryContext revision row.DeclarationFacts row.Declaration |> Option.exists(fun(scope,_)->scope=id))
                | part when part.StartsWith("Emission.Boundary.WritableBufferDeclarations",System.StringComparison.Ordinal) ->
                    boundary.WritableBufferDeclarations.Values |> Seq.exists(fun row -> row.DeclarationFacts.ContainsKey id)
                | "Emission.Boundary.ReadOnlyBufferDeclarations.DeclarationFacts" ->
                    boundary.ReadOnlyBufferDeclarations.Values |> Seq.exists(fun row ->
                        row.DeclarationFacts.ContainsKey id || boundaryContext revision row.DeclarationFacts row.Declaration |> Option.exists(fun(scope,_)->scope=id))
                | part when part.StartsWith("Emission.Boundary.ReadOnlyBufferDeclarations",System.StringComparison.Ordinal) ->
                    boundary.ReadOnlyBufferDeclarations.Values |> Seq.exists(fun row -> row.DeclarationFacts.ContainsKey id)
                | part when part.StartsWith("Emission.Boundary.ReadOnlyBufferUses",System.StringComparison.Ordinal) ->
                    boundary.ReadOnlyBufferUses.Values |> Seq.exists(fun row ->
                        row.Call = id || row.Declaration = id || row.Buffer = id || row.Residence = id ||
                        List.contains id row.Retirements || row.RetentionProof = id ||
                        row.AccessExclusivityProof = Some id ||
                        (match row.Crossing with
                         | BoundaryReadOnlyBufferCrossing.ExplicitZeroCopy(_, cNode, _, cov) -> cNode = id || cov = id
                         | BoundaryReadOnlyBufferCrossing.StaticImageNulBorrowed(_, orig, _, tp) -> orig = id || tp = id
                         | BoundaryReadOnlyBufferCrossing.CallScopedNulStaged(sb, _, _, tp) -> sb = id || tp = id) ||
                        (match row.Participants with ParticipantEvidence.Established ps -> ps |> List.exists(fun p -> p.Node = id) | ParticipantEvidence.Pending d -> d.Derived |> List.exists(fun p -> p.Node = id)))
                | "Emission.Boundary.BorrowedResultViewDeclarations.DeclarationFacts" ->
                    boundary.BorrowedResultViewDeclarations.Values |> Seq.exists(fun row ->
                        row.DeclarationFacts.ContainsKey id || boundaryContext revision row.DeclarationFacts row.Declaration |> Option.exists(fun(scope,_)->scope=id))
                | part when part.StartsWith("Emission.Boundary.BorrowedResultViewDeclarations",System.StringComparison.Ordinal) ->
                    boundary.BorrowedResultViewDeclarations.Values |> Seq.exists(fun row -> row.DeclarationFacts.ContainsKey id)
                | part when part.StartsWith("Emission.Boundary.BorrowedResultViewUses",System.StringComparison.Ordinal) ->
                    boundary.BorrowedResultViewUses.Values |> Seq.exists(fun row ->
                        row.Call = id || row.Declaration = id || row.Owner = id || row.View = id ||
                        row.CompanionCall = Some id || List.contains id row.CompanionArguments ||
                        List.contains id row.Invalidations || List.contains id row.Reads || row.ScopeProof = id ||
                        (match row.Participants with ParticipantEvidence.Established ps -> ps |> List.exists(fun p -> p.Node = id) | ParticipantEvidence.Pending d -> d.Derived |> List.exists(fun p -> p.Node = id)))
                | part when part.StartsWith("Emission.Boundary.BufferAbsences",System.StringComparison.Ordinal) ->
                    absenceFact id || boundary.Imports.ContainsKey id ||
                    boundary.ReadOnlyBufferDeclarations.ContainsKey id || boundary.WritableBufferDeclarations.ContainsKey id ||
                    boundaryType id || source.ContextHeaders.ContainsKey id
                | "Emission.Boundary.CountedEntryArrays.DeclarationFacts" ->
                    boundary.CountedEntryArrays.Values |> Seq.exists(fun row ->
                        row.DeclarationFacts.ContainsKey id ||
                        (boundaryQuoteBinding row.DeclarationFacts row.Identity
                         |> Option.bind (fun (bindingId, _) -> boundaryContext revision row.DeclarationFacts bindingId)
                         |> Option.exists (fun (scope, _) -> scope = id)))
                | part when part.StartsWith("Emission.Boundary.CountedEntryArrays",System.StringComparison.Ordinal) ->
                    boundary.CountedEntryArrays.Values |> Seq.exists(fun row ->
                        row.Identity = id || row.Import = id || row.Invocation = id || row.DeclarationFacts.ContainsKey id ||
                        (match row.Participants with ParticipantEvidence.Established ps -> ps |> List.exists(fun p -> p.Node = id) | ParticipantEvidence.Pending d -> d.Derived |> List.exists(fun p -> p.Node = id)))
                | "Emission.Boundary.SharedBufferPlacements.Obligations" ->
                    revision.CurrentClaims.ContainsKey id
                | "Emission.Boundary.SharedBufferPlacements.DeclarationFacts" ->
                    boundary.SharedBufferPlacements.Values |> Seq.exists (fun row ->
                        row.DeclarationFacts.ContainsKey id ||
                        boundaryContext revision row.DeclarationFacts row.Declaration |> Option.exists (fun (scope, _) -> scope = id))
                | part when part.StartsWith("Emission.Boundary.SharedBufferPlacements", System.StringComparison.Ordinal) ->
                    body id ||
                    (boundary.SharedBufferPlacements.Values |> Seq.exists (fun row ->
                        row.DeclarationFacts.ContainsKey id ||
                        (match row.Participants with
                         | ParticipantEvidence.Established ps -> ps |> List.exists (fun p -> p.Node = id)
                         | ParticipantEvidence.Pending d -> d.Derived |> List.exists (fun p -> p.Node = id))))
                | "Emission.Boundary.SharedBufferViewUses.PlacementDeclaration" ->
                    boundary.SharedBufferPlacements.ContainsKey id
                | "Emission.Boundary.SharedBufferViewUses.ExtentObligation"
                | "Emission.Boundary.SharedBufferViewUses.LayoutObligation"
                | "Emission.Boundary.SharedBufferViewUses.LifetimeObligation"
                | "Emission.Boundary.SharedBufferViewUses.ExclusivityObligation"
                | "Emission.Boundary.SharedBufferViewUses.SpaceExtentObligation" ->
                    revision.CurrentClaims.ContainsKey id
                | "Emission.Boundary.SharedBufferViewUses.Participants" ->
                    body id || boundary.SharedBufferPlacements.ContainsKey id || revision.CurrentClaims.ContainsKey id
                | part when part.StartsWith("Emission.Boundary.SharedBufferViewUses", System.StringComparison.Ordinal) ->
                    body id
                | "Emission.Boundary.ResourceDeclarations.DeclarationFacts" ->
                    boundary.ResourceDeclarations.Values |> Seq.exists (fun row ->
                        row.DeclarationFacts.ContainsKey id ||
                        ([row.Acquisition;row.Release] |> List.exists(fun declaration ->
                            resourceContext revision row declaration |> Option.exists(fun (scope,_) -> scope=id))))
                | part when part.StartsWith("Emission.Boundary.ResourceDeclarations", System.StringComparison.Ordinal) ->
                    boundary.ResourceDeclarations.Values |> Seq.exists (fun row -> row.DeclarationFacts.ContainsKey id)
                | "Emission.Boundary.ResourceAccesses" | "Emission.Boundary.ResourceAccesses.Site"
                | "Emission.Boundary.ResourceAccesses.Source" | "Emission.Boundary.ResourceAccesses.Acquisition"
                | "Emission.Boundary.ResourceAccesses.Selection" -> body id
                | "Emission.Boundary.ResourceAccesses.Declaration" -> resourceDeclaration id
                | "Emission.Boundary.ResourceAccesses.Cleanup" -> resourceClaim "foreign-resource-cleanup" id
                | "Emission.Boundary.ResourceAccesses.Participants" ->
                    boundary.ResourceAccesses.Values |> Seq.exists (fun row ->
                        row.Participants.Contains id && resourceAccessSupport row id)
                | "Emission.Boundary.ResourceEvidence.Platform" ->
                    boundary.ResourceEvidence |> Option.exists (fun evidence -> evidence.Platform = id && evidence.Premises.ContainsKey id)
                | "Emission.Boundary.ResourceEvidence.Core" -> resourceCore id
                | "Emission.Boundary.ResourceEvidence.Premises" ->
                    boundary.ResourceEvidence |> Option.exists (fun evidence ->
                        evidence.Premises.ContainsKey id || resourceProvenanceReference evidence id)
                | "Emission.Boundary.ResourceEvidence.Roots" | "Emission.Boundary.ResourceEvidence.Relations" -> body id
                | "Emission.Boundary.ResourceEvidence.Accesses" -> boundary.ResourceAccesses.ContainsKey id && body id
                | "Emission.Boundary.Calls.Resource" ->
                    boundary.Calls.Values |> Seq.exists (fun call -> call.Resource |> Option.exists (fun row -> resourceUseRole row id))
                | "Emission.Boundary.Imports.Result" | "Emission.Boundary.Calls.Result" -> resourceDeclaration id || boundary.BorrowedResultViewDeclarations.ContainsKey id
                | part when part.StartsWith("Emission.Boundary.CallbackAbsences",System.StringComparison.Ordinal) ->
                    absenceFact id || boundary.Imports.ContainsKey id || boundary.CallbackInvocations.ContainsKey id || boundaryType id || source.ContextHeaders.ContainsKey id
                | "Obligations.Body.OptionalEntryAbsenceArgumentConversion"
                | "CurrentClaims.Body.OptionalEntryAbsenceArgumentConversion" ->
                    body id || retirementReference true id || (boundary.CallbackAbsences.TryFind id |> Option.exists(absenceAccountCurrent boundary))
                | "Emission.Boundary.CallbackInvocations" | "Emission.Boundary.CallbackInvocations.Identity"
                | "Emission.Boundary.ClosedEntries.Invocation" -> boundary.CallbackInvocations.ContainsKey id
                | "Emission.Boundary.CallbackInvocations.Import" -> boundary.Imports.ContainsKey id
                | "Emission.Boundary.CallbackInvocations.Formal" -> boundaryType id
                | "Emission.Boundary.CallbackInvocations.Extent" ->
                    boundary.Imports.Values |> Seq.exists(fun imported -> imported.Binding=id)
                | "Emission.Boundary.CallbackInvocations.Scope" ->
                    boundary.CallbackInvocations.Values |> Seq.exists (fun invocation ->
                        invocation.Scope = id && (boundary.Imports.TryFind invocation.Import |> Option.exists (fun imported -> imported.DeclarationFacts.ContainsKey id)))
                | "Emission.Boundary.CallbackInvocations.Signature" ->
                    boundary.CountedEntryArrays.ContainsKey id || resourceDeclaration id || boundaryType id || body id
                | "Emission.Boundary.ClosedEntries" | "Emission.Boundary.ClosedEntries.Formation"
                | "Emission.Boundary.ClosedEntries.Operand" -> body id
                | "Emission.Boundary.ClosedEntries.Declaration" -> binding id || implementation id
                | "Emission.Boundary.ClosedEntries.Implementation" -> implementation id
                | "Emission.Boundary.ClosedEntries.Formals" | "Emission.Boundary.ClosedEntries.Body" -> typeFact id
                | "Emission.Boundary.ClosedEntries.Transport" -> body id || binding id || implementation id
                | "Emission.Boundary.ClosedEntries.Registrations" ->
                    boundary.ClosedEntries.Values |> Seq.exists(fun entry ->
                        entry.Registrations.Values |> Seq.exists(fun registration -> registration.Participants.Contains id && entry.Participants.Contains id))
                | "Emission.Boundary.ClosedEntries.Lifetime" ->
                    callable.Contracts.Values |> Seq.exists (fun contract ->
                        match contract.Convention with
                        | CallableConvention.CompilerOwnedPortable convention ->
                            List.contains id [convention.CodeLifetime.Module; convention.CodeLifetime.Binding; convention.CodeLifetime.Implementation]
                        | _ -> false)
                | "Emission.Boundary.ClosedEntries.Participants" when
                    boundary.ClosedEntries.Values |> Seq.exists(fun entry ->
                        entry.Registrations.Values |> Seq.exists(fun registration ->
                            registration.Participants.Contains id &&
                            (revision.Emission.Numeric.Values.TryFind registration.Call |> Option.exists(fun carrier -> carrier.Declaration=Some id)) &&
                            (revision.Emission.Numeric.ForeignResultUses |> List.exists(fun sourceUse ->
                                sourceUse.Application.Call=registration.Call && sourceUse.Application.Context=registration.Context &&
                                match sourceUse.Participants with
                                | ParticipantEvidence.Established rows -> rows |> List.exists(fun row -> row.Node=id && row.Role=ParticipantRole.ForeignResultDestination)
                                | _ -> false)))) -> true
                | "Emission.Boundary.ClosedEntries.Participants" when
                    boundary.ClosedEntries.Values |> Seq.exists (fun entry ->
                        entry.Participants.Contains id &&
                        (callable.Carriers.TryFind entry.Formation |> Option.exists (fun carrier -> carrier.Contract = Ok id)) &&
                        callable.Contracts.ContainsKey id) -> true
                | "Emission.Boundary.CallbackInvocations.Participants" | "Emission.Boundary.ClosedEntries.Participants" ->
                    body id || typeFact id || implementation id || source.ContextHeaders.ContainsKey id || declarationFact id || boundary.Imports.ContainsKey id
                | "Emission.Boundary.Loading.Identity" | "Emission.Boundary.Loading.Binding"
                | "Emission.Boundary.Loading.Platform" | "Emission.Boundary.Loading.Core" -> loadingFact id
                | "Emission.Boundary.Loading.DeclarationFacts" | "Emission.Boundary.Loading.Participants" -> loadingSupport id
                | "Emission.Boundary.Entries" | "Emission.Boundary.Entries.Formation"
                | "Emission.Boundary.Entries.Operand" -> body id
                | "Emission.Boundary.Entries.Import" -> boundary.Imports.ContainsKey id
                | "Emission.Boundary.Entries.Declaration" -> entryDeclaration id
                | "Emission.Boundary.Entries.Loading" -> entryLoading id
                | "Emission.Boundary.Entries.Transport" | "Emission.Boundary.Entries.Participants" -> entrySupport id
                | "Emission.Boundary.Calls.Entry" -> boundary.Entries.ContainsKey id
                | "Emission.Callable.Carriers.Contract" | "Codata.CallableCarriers.Contract" -> callable.Contracts.ContainsKey id
                | "Emission.Callable.Carriers.Lifetime" | "Codata.CallableCarriers.Lifetime" -> true
                | "Emission.Numeric.OccurrenceRepresentations (values)" | "Emission.Numeric.TypeRepresentations (values)" -> callable.AggregateSlots.ContainsKey id
                | "Emission.Numeric.SourceTypes" | "Emission.Numeric.OccurrenceRepresentations"
                | "Emission.Callable.ValueShapes" | "Emission.Callable.ValueShapes (values)"
                | "Emission.Callable.AliasTargets" | "Emission.Callable.AliasTargets (values)"
                | "Emission.Callable.Supports" | "Emission.Callable.UnitNodes" | "Emission.Callable.ClosedData" -> typeFact id || boundaryType id
                | "ModuleClassifications" | "Emission.Boundary.ByScope"
                | "Emission.Spatial.ByScope" -> body id || source.ContextHeaders.ContainsKey id
                | "Emission.Callable.SignatureData" -> body id || callable.Declarations.ContainsKey id || callable.Carriers.ContainsKey id
                | "Emission.Callable.SignatureData (values)" | "Emission.Callable.Calls.SignatureData"
                | "Emission.Callable.Calls.Parameters" | "Emission.Callable.Calls.Result"
                | "Emission.Callable.Declarations.Parameters" | "Emission.Callable.Declarations.Result"
                | "Emission.Callable.Carriers.Parameters" | "Emission.Callable.Carriers.Result"
                | "Emission.Callable.Carriers.ParameterShapes" | "Emission.Callable.Carriers.ResultShape"
                | "Codata.CallableCarriers.Parameters" | "Codata.CallableCarriers.Result"
                | "Codata.CallableCarriers.ParameterShapes" | "Codata.CallableCarriers.ResultShape"
                | "Emission.Callable.Carriers.OmittedParameters" | "Codata.CallableCarriers.OmittedParameters"
                | "Emission.Callable.Arguments (values)" -> typeFact id
                | "Emission.Callable.Declarations" | "Emission.Callable.Declarations.Lookup"
                | "Emission.Callable.Declarations.Implementation"
                | "Emission.Callable.Symbols"
                | "Emission.Callable.Carriers.Implementation" | "Codata.CallableCarriers.Implementation"
                | "Codata.KnownCallables.Implementation" | "Emission.Callable.DirectCallees (values)"
                | "Emission.Storage.DefinitionOnlyThunks" | "Emission.Callable.DefinitionOnlyLambdas" -> body id || implementation id
                | "Emission.Callable.FunctionBindings" | "Emission.Callable.DefinitionOnlyBindings"
                | "Emission.Callable.Symbols (values)" | "Emission.Callable.Declarations.Name"
                    -> body id || binding id || implementation id
                | "Codata.Curry.PartialApplications.TargetBindingId" | "Codata.Curry.SaturatedCalls.TargetBindingId" -> body id || binding id
                | "Emission.Callable.Declarations.Parent" -> body id || source.ContextHeaders.ContainsKey id
                | "Emission.Boundary.Imports" | "Emission.Boundary.Imports.Identity" -> boundary.Imports.ContainsKey id
                | "Emission.Boundary.Imports.Binding" | "Emission.Boundary.Imports.DeclarationPath"
                | "Emission.Boundary.ResultHypotheses.Declaration"
                | "Emission.Boundary.DeclarationLeaves" | "Emission.Boundary.DeclarationOnly" -> body id || declarationFact id || boundaryType id || source.ContextHeaders.ContainsKey id
                | "Emission.Boundary.Imports.Scope" -> source.ContextHeaders.ContainsKey id
                | "Emission.Boundary.ResultHypotheses.Quote" ->
                    boundary.ResultHypotheses
                    |> List.exists (fun hypothesis -> foreignHypothesisFact revision hypothesis id)
                | "Emission.Numeric.ForeignResultUses.Application" ->
                    revision.Emission.Numeric.ForeignResultUses
                    |> List.exists (fun account -> foreignApplicationFact revision account.Application id)
                | "Obligations.Body.ForeignResultCoverage"
                | "CurrentClaims.Body.ForeignResultCoverage" -> body id || foreignBodyFact id
                | "Obligations.Body.ResourceConversion" | "CurrentClaims.Body.ResourceConversion" -> resourceBodyRole false id
                | "Obligations.Body.ResourceCleanup" | "CurrentClaims.Body.ResourceCleanup" -> resourceBodyRole true id
                | "Obligations.Body.OptionalEntryArgumentConversion"
                | "CurrentClaims.Body.OptionalEntryArgumentConversion" ->
                    revision.CurrentClaims.Values |> Seq.exists (fun claim ->
                        match claim.Body with
                        | ObligationBody.OptionalEntryArgumentConversion model ->
                            (List.contains id [model.Call;model.Actual;model.Construction;model.Payload;model.Formation] && body id) ||
                            (id=model.Invocation && boundary.CallbackInvocations.ContainsKey id) || retirementReference false id
                        | _ -> false)
                | "Obligations.Body.ZeroCopyBufferExtent" | "CurrentClaims.Body.ZeroCopyBufferExtent"
                | "Obligations.Body.BufferRetentionDomination" | "CurrentClaims.Body.BufferRetentionDomination"
                | "Obligations.Body.UncountedPathTermination" | "CurrentClaims.Body.UncountedPathTermination"
                | "Obligations.Body.BorrowedResultViewScope" | "CurrentClaims.Body.BorrowedResultViewScope"
                | "Obligations.Body.BufferAbsenceArgumentConversion" | "CurrentClaims.Body.BufferAbsenceArgumentConversion" ->
                    body id ||
                    (revision.CurrentClaims.Values |> Seq.exists (fun claim ->
                        match claim.Body with
                        | ObligationBody.ZeroCopyBufferExtent m -> List.contains id [m.Call; m.Declaration; m.Buffer; m.Count; m.CountCoverage]
                        | ObligationBody.BufferRetentionDomination m -> List.contains id [m.Call; m.Declaration; m.Buffer; m.Residence]
                        | ObligationBody.UncountedPathTermination m ->
                            List.contains id [m.Call; m.Declaration; m.Source] ||
                            (match m.Mode with UncountedPathStagingMode.CallScopedStaged(sb, _) -> sb = id | _ -> false)
                        | ObligationBody.BorrowedResultViewScope m -> List.contains id [m.Call; m.Declaration; m.Owner; m.View]
                        | ObligationBody.BufferAbsenceArgumentConversion m ->
                            List.contains id [m.Call; m.Actual; m.Construction; m.Absence] &&
                            (m.Absence <> id || (boundary.BufferAbsences.TryFind id |> Option.exists (bufferAbsenceAccountCurrent boundary)))
                        | _ -> false))
                | "Obligations.Body"
                | "CurrentClaims.Body" -> body id
                | "Emission.Boundary.IntrinsicWriteImports.Scope" -> source.ContextHeaders.ContainsKey id
                | "Emission.Boundary.Imports.Parameters" ->
                    boundaryType id || boundary.CallbackInvocations.ContainsKey id || resourceDeclaration id ||
                    boundary.WritableBufferDeclarations.ContainsKey id || boundary.ReadOnlyBufferDeclarations.ContainsKey id
                | "Emission.Boundary.Imports.SourceTypes" -> boundaryType id
                | "Emission.Boundary.ByScope (values)" | "Emission.Boundary.Calls.Import" -> boundary.Imports.ContainsKey id
                | "Emission.Spatial.Kernels.Scope" | "Emission.Spatial.Hardware.Scope" -> body id || source.ContextHeaders.ContainsKey id
                | "Emission.Boundary.Calls.Callee" -> body id
                | "Emission.Boundary.Calls.SourceTypes" -> body id || boundaryType id
                // These declaration handles accompany the selected numeric or
                // byte-pool fact; no consumer dereferences their source body.
                | "Emission.Numeric.Values.Declaration" | "Emission.Numeric.Operations.Declaration"
                | "Emission.Numeric.IndexTransports.PointerDeclaration" | "StaticStringPool.DeclarationNode"
                | "Emission.Boundary.ByteViews.RepresentationDeclaration"
                | "Emission.Boundary.IntrinsicWriteImports.Core" | "Emission.Boundary.IntrinsicWriteImports.ReturnContract"
                | "Emission.Boundary.IntrinsicWriteImports.Endpoint" | "Emission.Boundary.IntrinsicWriteImports.Surface" -> true
                | "Codata.EnvironmentLayouts.Obligations" | "Codata.LazyLayouts.Obligations"
                | "Codata.ContinuationFrames.Obligations" | "Emission.Numeric.Values.Obligations"
                | "Emission.Numeric.Operations.Obligations" | "Emission.Numeric.IndexTransports.Obligation"
                | "Emission.Spatial.Hardware.Obligations" | "Emission.Spatial.Kernels.Obligations"
                | "Codata.AsyncFormations.Obligations" | "Codata.AsyncActivations.Obligations"
                | "Codata.AsyncSuspensions.Obligations" | "Codata.AsyncOrchestrations.SynchronizationObligations"
                | "Codata.RegionAllocations.Obligations" | "Codata.RegionCallPassings.Obligations"
                | "Codata.RegionCopyEndpoints.EscapeDischargeObligation" -> revision.CurrentClaims.ContainsKey id
                | "Codata.AsyncFormations.Frame" | "Codata.AsyncSuspensions.Frame" ->
                    body id || revision.Codata.ContinuationFrames.ContainsKey id
                | "Codata.AsyncActivations.Formation" | "Codata.AsyncSuspensions.Formation" ->
                    body id || revision.Codata.AsyncFormations.ContainsKey id
                | "Codata.AsyncOrchestrations.Children"
                | "Codata.AsyncOrchestrations.WorkDependencies"
                | "Codata.AsyncOrchestrations.ResultOrdering" ->
                    body id || revision.Codata.AsyncFormations.ContainsKey id || revision.Codata.AsyncActivations.ContainsKey id
                | "Codata.AsyncSuspensions.SpanningRetentions" ->
                    body id ||
                    revision.Codata.RegionAllocations.ContainsKey id ||
                    revision.Emission.Boundary.BorrowedResultViewUses.ContainsKey id ||
                    revision.Emission.Boundary.SharedBufferViewUses.ContainsKey id ||
                    (revision.Emission.Boundary.ReadOnlyBufferUses |> Map.exists (fun (callId, _) u -> callId = id || u.Buffer = id || u.Residence = id)) ||
                    revision.Emission.Boundary.ResourceAccesses.ContainsKey id ||
                    revision.CurrentClaims.ContainsKey id
                | "Codata.RegionCopyEndpoints.Returned" ->
                    body id ||
                    (revision.Codata.RegionCopyEndpoints.Values |> Seq.exists(fun copy -> copy.Returned |> Option.exists(fun life -> life.Space=id)) &&
                     revision.Emission.Memory.Operations.Values |> Seq.exists(function MemoryWitnessOperation.Region row -> row.Declarations.ContainsKey id | _ -> false))
                | "Codata.RegionAllocations.SpacePlacement" ->
                    body id ||
                    (revision.Emission.Memory.Operations.Values |> Seq.exists(function MemoryWitnessOperation.Region row -> row.Declarations.ContainsKey id | _ -> false)) ||
                    revision.Emission.Boundary.SharedBufferPlacements.ContainsKey id ||
                    (revision.Codata.ProgramStorage.Entries.Values |> Seq.exists (fun e -> e.SpaceNode = id))
                | "Codata.RegionCallPassings.Region"
                | "Codata.RegionCallPassings.AllocationProvenance"
                | "Codata.RegionCopyEndpoints.SourceRegion"
                | "Codata.RegionCopyEndpoints.DestinationRegion" ->
                    body id || revision.Codata.RegionAllocations.ContainsKey id
                | "Emission.Storage.EnvironmentReservations" | "Emission.Storage.EnvironmentReservations.Claim"
                | "Emission.Storage.ProgramInitializationOrders.Claim"
                | "Emission.Storage.EnvironmentResidences.ReservationClaim"
                | "Emission.Storage.EnvironmentResidences.LayoutClaims" -> revision.CurrentClaims.ContainsKey id
                | "Emission.Storage.EnvironmentReservations.Binding" | "Emission.Storage.EnvironmentResidences.Binding"
                | "Emission.Storage.ProgramInitializationOrders" | "Emission.Storage.ProgramInitializationOrders.Binding" -> body id || binding id
                | "Emission.Storage.EnvironmentFactoryResults.Factory"
                | "Emission.Storage.EnvironmentResidences.Implementation" -> implementation id
                | "Emission.Storage.EnvironmentFactoryResults.Formal"
                | "Emission.Storage.EnvironmentResidences.Formal" -> typeFact id
                | "Emission.Storage.EnvironmentResidences.Owner" -> revision.Codata.EnvironmentLayouts.ContainsKey id
                | "Emission.Storage.EnvironmentFactoryResults.Constructor" -> revision.Codata.EnvironmentDestinations.ContainsKey id && body id
                | _ -> body id
        let stored =
            named revision
            |> List.collect (fun (part, ids) ->
                match part with
                | "Codata.Mmio.Binding" | "Foreign.Mmio.Arguments" -> []
                | _ -> ids |> List.distinct |> List.filter (fun id -> not (role part id)) |> List.map (missingBody part))
        let kinds =
            revision.Nodes |> Map.toList |> List.collect (fun (site, node) ->
                let kindIds =
                    IntegrityNamed.named { Revision.empty revision.Header.Producer with Nodes = Map.ofList [site, node] }
                    |> List.find (fun (part, _) -> part = "Nodes.Kind") |> snd |> List.distinct
                let bindingUse id =
                    match node.Kind with
                    | SemanticKind.VarRef(_, Some target) when id = target ->
                        source.BindingUses.TryFind site |> Option.exists (fun bindingUse -> bindingUse.Binding = target && not (System.String.IsNullOrWhiteSpace bindingUse.Name))
                    | _ -> false
                let omittedChild id =
                    source.Children.TryFind site |> Option.defaultValue []
                    |> List.exists (fun child ->
                        match child.Traversal with
                        | ChildTraversal.SourceOmitted(_, target) | ChildTraversal.EnterImported(_, _, target) -> target = id
                        | _ -> false)
                kindIds |> List.choose (fun id ->
                    match node.Kind with
                    | SemanticKind.VarRef(_, Some target) when id = target ->
                        if bindingUse id then None else Some(missingRow "Nodes.Kind" "SourceReadings.BindingUses (matching reference)" target)
                    | _ when body id || omittedChild id -> None
                    | _ -> Some(missingBody "Nodes.Kind" id)))
        let edges =
            revision.Edges |> List.collect (fun edge ->
                let exactRows =
                    match edge.Role with
                    | EdgeRole.Constrains ->
                        if revision.CurrentClaims.ContainsKey edge.Target then [] else [missingRow "Edges.Target" "CurrentClaims" edge.Target]
                    | EdgeRole.OrdinaryInactiveImplementation ->
                        match revision.Emission.Ordinary.Inactivity.TryFind edge.Target with
                        | Some proof ->
                            let expected = [proof.Entry; proof.Body] @ proof.Parameters @ (proof.Uses |> Map.keys |> Seq.toList) @ Set.toList proof.Excluded @ Set.toList proof.Calls
                            if edge.Class = EdgeClass.Demand && edge.Ordinal = proof.Parameters.Length && edge.Sources = expected then []
                            else [defect "Edges" edge.Target "The inactive execution relation differs from its typed source row."]
                        | None -> [missingRow "Edges.Target" "Emission.Ordinary.Inactivity" edge.Target]
                    | EdgeRole.StringByteView view ->
                        [if edge.Target <> view.Site then yield defect "Edges.Target" edge.Target "The byte-view edge target differs from its typed site."
                         if not (body view.Site) then yield missingBody "Edges.Target" view.Site
                         for id in [view.Source; view.ExtentSource] do
                             if not (typeFact id) then yield missingRow "Edges.Role" "live operand or callable signature data" id]
                    | EdgeRole.StringExtent extent ->
                        [if edge.Target <> extent.Site then yield defect "Edges.Target" edge.Target "The extent edge target differs from its typed site."
                         if not (body extent.Site) then yield missingBody "Edges.Target" extent.Site
                         for id in [extent.Source; extent.ExtentSource] do
                             if not (typeFact id) then yield missingRow "Edges.Role" "live operand or callable signature data" id]
                    | EdgeRole.BoundaryDomain domain ->
                        // Hypothesis quotes are stored declaration evidence,
                        // not executable bodies. Check their exact typed role;
                        // the same ID in any other position still needs a body.
                        let remaining = { edge with Role = EdgeRole.BoundaryDomain { domain with ResultHypotheses = [] } }
                        let edgeNames = IntegrityNamed.named { Revision.empty revision.Header.Producer with Edges = [remaining] }
                        [ yield! edgeNames |> List.collect (fun (part, ids) ->
                              ids |> List.distinct |> List.filter (fun id -> not (body id)) |> List.map (missingBody part))
                          for hypothesis in domain.ResultHypotheses do
                              if not (body hypothesis.Declaration) then
                                  yield missingBody "Edges.Role" hypothesis.Declaration
                              if not (foreignHypothesisFact revision hypothesis hypothesis.Quote && foreignBodyFact hypothesis.Quote) then
                                  yield missingRow "Edges.Role" "the exact foreign-result hypothesis and current coverage claim" hypothesis.Quote ]
                    | _ ->
                        let edgeNames = IntegrityNamed.named { Revision.empty revision.Header.Producer with Edges = [edge] }
                        edgeNames |> List.collect (fun (part, ids) ->
                            ids |> List.distinct |> List.filter (fun id -> not (body id)) |> List.map (missingBody part))
                exactRows)
            |> List.distinct
        // Generated names discard the row key and nested role. Keep the typed
        // positions here while sharing the original role authority above.
        let mmio =
            [ for KeyValue(_, row) in revision.Codata.Mmio do
                  for binding in Option.toList row.Binding do
                      // DeclarationNodes are the source-authored, body-free
                      // provenance account in this binding, not executable bodies.
                      for predicate in binding.Predicates do
                          for id in predicate.Declaration :: predicate.Expression :: predicate.Dependencies do
                              if not (role "Codata.Mmio.Binding" id) then
                                  yield missingBody "Codata.Mmio.Binding" id
              for KeyValue(site, row) in revision.Foreign.Mmio do
                  if row.Site <> site then
                      yield defect "Foreign.Mmio.Site" site
                          "The MMIO operation is filed under a different site identity."
                  for id in row.Arguments do
                      let omittedHere =
                          source.Children.TryFind site |> Option.defaultValue []
                          |> List.exists (fun child ->
                              match child.Traversal with
                              | ChildTraversal.SourceOmitted(_, target) -> target = id
                              | _ -> false)
                      if not (role "Foreign.Mmio.Arguments" id || omittedHere) then
                          yield missingBody "Foreign.Mmio.Arguments" id ]
            |> List.distinct
        stored @ kinds @ edges @ mmio

    /// Source-authored callable component integrity, independent of witnessing.
    let callableAggregates revision : IntegrityViolation list =
        CallableAggregateIntegrity.check revision
        |> List.map (fun (part, site, reason) -> { Part = part; Node = Some site; Reason = reason })

    /// Stored agreement only. Source premises can describe dormant declarations
    /// absent from executable Nodes; this reader never repeats their use census.
    let ordinaryDemand (revision: Revision) : IntegrityViolation list =
        let part = "Emission.Ordinary.Inactivity"
        let defect site reason = { Part = part; Node = Some site; Reason = reason }
        [ for KeyValue(site, proof) in revision.Emission.Ordinary.Inactivity do
              let support =
                  [proof.Implementation; proof.Entry; proof.Body] @ proof.Parameters @
                  Set.toList proof.Roots @ Set.toList proof.Excluded @ Set.toList proof.Calls @
                  (proof.Uses |> Map.toList |> List.collect (fun (source, uses) ->
                      source :: (uses |> List.collect (fun (_, _, _, sources, target) -> target :: sources))))
                  |> Set.ofList
              if site <> proof.Implementation || site = proof.Entry || proof.Roots.Contains site ||
                 proof.Excluded.Contains site || proof.Excluded.Contains proof.Entry ||
                 List.contains proof.Body proof.Parameters ||
                 (List.distinct proof.Parameters).Length <> proof.Parameters.Length ||
                 not (Set.isSubset (Set.ofList proof.Parameters) proof.Excluded) ||
                 not (Set.isSubset proof.Calls proof.Excluded) then
                  yield defect site "The inactive implementation, entry, ordered formals or excluded execution sites disagree."
              if (proof.SourcePremises |> Map.keys |> Set.ofSeq) <> support then
                  yield defect site "The inactive use inventory lacks its exact immutable source premises."
              match proof.SourcePremises.TryFind site with
              | Some premise when premise.Shape.Form = "lambda" && not premise.HasExtern &&
                                  List.tryHead premise.Shape.Text = Some "RegularClosure" &&
                                  List.tryHead premise.Shape.Numbers = Some(bigint proof.Parameters.Length) ->
                  let head = proof.Parameters @ [proof.Body]
                  let captures =
                      match premise.Shape.Numbers with
                      | _ :: count :: copiedCount :: flags when count >= 0I && count = copiedCount &&
                                                               count <= bigint System.Int32.MaxValue &&
                                                               bigint flags.Length = count * 2I &&
                                                               (flags |> List.forall (fun flag -> flag = 0I || flag = 1I)) ->
                          flags |> List.chunkBySize 2 |> List.sumBy (fun pair -> int pair[1]) |> Some
                      | _ -> None
                  let referencesAgree =
                      match captures with
                      | Some count -> premise.Shape.References.Length = head.Length + count &&
                                      List.take head.Length premise.Shape.References = head
                      | None -> false
                  if not referencesAgree then
                      yield defect site "The inactive source premise differs from its ordered formal/body and capture incidence."
                  match revision.Nodes.TryFind site with
                  | Some { Kind = SemanticKind.Lambda(parameters, body, captures, _, context) } ->
                      let actualParameters = parameters |> List.map (fun (_, _, id) -> id)
                      let references = actualParameters @ [body] @ (captures |> List.choose _.SourceNodeId)
                      let numbers =
                          [bigint parameters.Length; bigint captures.Length; bigint captures.Length] @
                          (captures |> List.collect (fun capture ->
                              [if capture.IsMutable then 1I else 0I; if capture.SourceNodeId.IsSome then 1I else 0I]))
                      let text = string context :: (parameters |> List.map (fun (name, _, _) -> name)) @ (captures |> List.map _.Name)
                      let types = (parameters |> List.map (fun (_, ty, _) -> ty)) @ (captures |> List.map _.Type)
                      if context <> LambdaContext.RegularClosure || actualParameters <> proof.Parameters || body <> proof.Body ||
                         premise.Shape.References <> references || premise.Shape.Numbers <> numbers ||
                         premise.Shape.Text <> text || premise.EmbeddedTypes <> types then
                          yield defect site "The inactive premise differs from its live ordinary implementation and ordered signature."
                  | Some _ -> yield defect site "The inactive implementation no longer has a live lambda shape."
                  | None -> ()
              | _ -> yield defect site "An inactive row lacks an ordinary source implementation premise."
              for formal in proof.Parameters do
                  match proof.SourcePremises.TryFind formal with
                  | Some premise when premise.Shape.Form = "pattern-binding" -> ()
                  | _ -> yield defect site "An inactive formal lacks its typed source binding premise."
              for call in proof.Calls do
                  match proof.SourcePremises.TryFind call with
                  | Some premise when premise.Shape.Form = "application" -> ()
                  | _ -> yield defect site "An excluded invocation lacks its exact source application premise."
              for KeyValue(source, uses) in proof.Uses do
                  if uses <> (uses |> List.distinct |> List.sort) ||
                     (uses |> List.exists (fun (cls, _, ordinal, sources, _) ->
                         (cls <> EdgeClass.Structural && cls <> EdgeClass.Reference) || ordinal < 0 || not (List.contains source sources))) then
                      yield defect site "The inactive use census has malformed or repeated typed incidence."
              for KeyValue(id, premise) in proof.SourcePremises do
                  match revision.Nodes.TryFind id with
                  | Some node when node.Type <> premise.Shape.SourceType || node.Children <> premise.Shape.Children || node.Parent <> premise.Shape.Parent ->
                      yield defect site "The inactive source premise differs from its live type or structural incidence."
                  | _ -> () ]

    /// Settled A-01..A-06 async formation, activation, suspension, orchestration, and region
    /// allocation, per-call ownership/borrowing, and escape/copyOut/copyTo contracts (#27).
    let asyncAndRegionRows (revision: Revision) : IntegrityViolation list =
        let codata = revision.Codata
        let body id = revision.Nodes.ContainsKey id
        let defect part site reason = { Part = part; Node = Some site; Reason = reason }
        let isPowerOfTwoInt (value: int) = value > 0 && (value &&& (value - 1)) = 0
        let validSpacePlacement (id: NodeId) =
            body id ||
            (revision.Emission.Memory.Operations.Values |> Seq.exists(function MemoryWitnessOperation.Region row -> row.Declarations.ContainsKey id | _ -> false)) ||
            revision.Emission.Boundary.SharedBufferPlacements.ContainsKey id ||
            (codata.ProgramStorage.Entries.Values |> Seq.exists (fun e -> e.SpaceNode = id))
        let validParticipantNode (id: NodeId) =
            body id ||
            (revision.Emission.Memory.Operations.Values |> Seq.exists(function MemoryWitnessOperation.Region row -> row.Declarations.ContainsKey id | _ -> false)) ||
            revision.CurrentClaims.ContainsKey id ||
            revision.SourceReadings.ContextHeaders.ContainsKey id ||
            codata.ContinuationFrames.ContainsKey id ||
            codata.AsyncFormations.ContainsKey id ||
            codata.AsyncActivations.ContainsKey id ||
            codata.RegionAllocations.ContainsKey id ||
            revision.Emission.Boundary.BorrowedResultViewUses.ContainsKey id ||
            revision.Emission.Boundary.SharedBufferViewUses.ContainsKey id ||
            (revision.Emission.Boundary.ReadOnlyBufferUses |> Map.exists (fun (callId, _) u -> callId = id || u.Buffer = id || u.Residence = id)) ||
            revision.Emission.Boundary.ResourceAccesses.ContainsKey id ||
            revision.Emission.Boundary.SharedBufferPlacements.ContainsKey id ||
            (codata.ProgramStorage.Entries.Values |> Seq.exists (fun e -> e.SpaceNode = id))
        let validParticipants (requiredNodes: NodeId list) (participants: Participant list) =
            not participants.IsEmpty &&
            (participants |> List.forall (fun p -> p.Ordinal >= 0 && validParticipantNode p.Node && validParticipantNode p.Group)) &&
            (participants |> List.map (fun p -> p.Group, p.Ordinal) |> List.distinct).Length = participants.Length &&
            (requiredNodes |> List.forall (fun n -> participants |> List.exists (fun p -> p.Node = n)))
        let validSettledClaim (allowedSubjects: NodeId list) (claimId: NodeId) =
            match revision.CurrentClaims.TryFind claimId, revision.ObligationSources.TryFind claimId with
            | Some info, Some sourceGroups when
                List.contains info revision.Obligations &&
                not (System.String.IsNullOrWhiteSpace info.Id) &&
                (allowedSubjects |> List.exists (fun subj -> sourceGroups |> List.exists (List.contains subj))) ->
                match info.Body with
                | ObligationBody.Pending _ -> false
                | _ -> true
            | _ -> false
        let workDependenciesAcyclic (children: NodeId list) (edges: (NodeId * NodeId) list) : bool =
            let childSet = Set.ofList children
            let validEdges =
                edges
                |> List.distinct
                |> List.filter (fun (u, v) -> childSet.Contains u && childSet.Contains v)
            let emptyAdj = childSet |> Set.toList |> List.map (fun v -> v, []) |> Map.ofList
            let emptyDeg = childSet |> Set.toList |> List.map (fun v -> v, 0) |> Map.ofList
            let adj, inDeg =
                validEdges
                |> List.fold (fun (adjAcc: Map<NodeId, NodeId list>, degAcc: Map<NodeId, int>) (u, v) ->
                    let prevAdj = adjAcc |> Map.tryFind u |> Option.defaultValue []
                    let prevDeg = degAcc |> Map.tryFind v |> Option.defaultValue 0
                    adjAcc.Add(u, v :: prevAdj), degAcc.Add(v, prevDeg + 1)) (emptyAdj, emptyDeg)
            let initialQueue =
                [ for v in childSet do
                      if (inDeg |> Map.tryFind v |> Option.defaultValue 0) = 0 then
                          yield v ]
            let rec loop (queue: NodeId list) (deg: Map<NodeId, int>) (visited: int) : bool =
                match queue with
                | [] -> visited = childSet.Count
                | u :: rest ->
                    let neighbors = adj |> Map.tryFind u |> Option.defaultValue []
                    let nextQueue, nextDeg =
                        neighbors
                        |> List.fold (fun (qAcc, dAcc: Map<NodeId, int>) v ->
                            let curD = (dAcc |> Map.tryFind v |> Option.defaultValue 1) - 1
                            let dAcc' = dAcc.Add(v, curD)
                            if curD = 0 then (v :: qAcc, dAcc') else (qAcc, dAcc')) (rest, deg)
                    loop nextQueue nextDeg (visited + 1)
            loop initialQueue inDeg 0
        let owningBackingRegionsForSlot (slotId: NodeId) : NodeId list =
            [ for KeyValue(regId, reg) in codata.RegionAllocations do
                  if regId = slotId || List.contains slotId reg.AllocatedValues then yield regId
              for KeyValue(uKey, u) in revision.Emission.Boundary.BorrowedResultViewUses do
                  if uKey = slotId || u.View = slotId || u.Call = slotId then yield uKey
              for KeyValue(uKey, u) in revision.Emission.Boundary.SharedBufferViewUses do
                  if uKey = slotId || u.Site = slotId || u.RegionAcquisitionCall = slotId || List.contains slotId u.ViewProjections then yield uKey
              for KeyValue((callId, _), u) in revision.Emission.Boundary.ReadOnlyBufferUses do
                  if callId = slotId || u.Buffer = slotId || u.Residence = slotId then yield callId
              for KeyValue(accKey, u) in revision.Emission.Boundary.ResourceAccesses do
                  if accKey = slotId || u.Site = slotId || u.Source = slotId || u.Acquisition = slotId then yield accKey ]
            |> List.distinct
        let backingRegionPremise (bindingId: NodeId) (backingId: NodeId) : (NodeId list) option =
            match codata.RegionAllocations.TryFind backingId with
            | Some reg when
                reg.ByteExtent > 0L &&
                reg.Capacity >= reg.ByteExtent &&
                not reg.ScopeExitReleases.IsEmpty &&
                (reg.Region = bindingId || List.contains bindingId reg.AllocatedValues) ->
                Some (reg.ScopeExitReleases |> List.map snd)
            | _ ->
                match revision.Emission.Boundary.BorrowedResultViewUses.TryFind backingId with
                | Some vu when vu.Call = bindingId || vu.View = bindingId || backingId = bindingId ->
                    Some vu.Invalidations
                | _ ->
                    match revision.Emission.Boundary.SharedBufferViewUses.TryFind backingId with
                    | Some vu when vu.Site = bindingId || vu.RegionAcquisitionCall = bindingId || List.contains bindingId vu.ViewProjections || backingId = bindingId ->
                        Some (Option.toList vu.RegionReleaseCall)
                    | _ ->
                        let matchingRoUses =
                            revision.Emission.Boundary.ReadOnlyBufferUses
                            |> Map.toList
                            |> List.choose (fun ((callId, _), u) ->
                                if (callId = backingId || u.Buffer = backingId || u.Residence = backingId) &&
                                   (u.Buffer = bindingId || u.Call = bindingId || u.Residence = bindingId) then
                                    Some u
                                else
                                    None)
                        if not matchingRoUses.IsEmpty then
                            Some (matchingRoUses |> List.collect _.Retirements |> List.distinct)
                        else
                            match revision.Emission.Boundary.ResourceAccesses.TryFind backingId with
                            | Some ra when ra.Site = bindingId || ra.Source = bindingId || ra.Acquisition = bindingId || backingId = bindingId ->
                                Some [ ra.Cleanup ]
                            | _ -> None
        [ // A-01: AsyncFormation
          for KeyValue(key, row) in codata.AsyncFormations do
              let accountOk =
                  key = row.Formation &&
                  body row.Formation && body row.Callable && body row.Body &&
                  body row.ResultStorage && body row.LifetimeScope && body row.CompletionProtocol &&
                  row.Callable <> row.Formation && row.Body <> row.Formation &&
                  (row.CapturedBindings |> List.forall body) &&
                  (List.distinct row.CapturedBindings).Length = row.CapturedBindings.Length
              let boundaryOk =
                  not (codata.AsyncActivations.ContainsKey row.Formation) &&
                  not (codata.AsyncActivations.Values |> Seq.exists (fun act -> act.Site = row.Formation)) &&
                  row.ResultStorage <> row.Formation &&
                  row.CompletionProtocol <> row.Formation
              let frameOk =
                  match codata.ContinuationFrames.TryFind row.Frame with
                  | Some frame ->
                      let captureSources =
                          frame.Slots
                          |> List.filter _.IsCapture
                          |> List.map _.Source
                          |> Set.ofList
                      frame.Owner = row.Frame &&
                      (frame.Generator = row.Formation || frame.Generator = row.Callable || frame.Generator = row.Body) &&
                      (row.CapturedBindings |> List.forall captureSources.Contains)
                  | None -> false
              let allowedSubjects =
                  [ row.Formation; row.Callable; row.Body; row.Frame; row.ResultStorage; row.LifetimeScope; row.CompletionProtocol ]
                  @ row.CapturedBindings
              let obligationsOk =
                  not row.Obligations.IsEmpty &&
                  (List.distinct row.Obligations).Length = row.Obligations.Length &&
                  (row.Obligations |> List.forall (validSettledClaim allowedSubjects))
              let requiredNodes =
                  [ row.Formation; row.Callable; row.Body; row.ResultStorage; row.Frame; row.LifetimeScope; row.CompletionProtocol ]
                  @ row.CapturedBindings
              let participantsOk = validParticipants requiredNodes row.Participants
              if not accountOk then
                  yield defect "Codata.AsyncFormations.Account" key "The async formation row lacks its callable, body, result storage, lifetime scope, capture bindings, or completion protocol."
              if not boundaryOk then
                  yield defect "Codata.AsyncFormations.Boundary" key "The async formation conflates deferred computation formation with activation."
              if not frameOk then
                  yield defect "Codata.AsyncFormations.Frame" key "The async formation lacks a settled continuation frame covering its captured bindings."
              if not obligationsOk then
                  yield defect "Codata.AsyncFormations.Obligations" key "The async formation lacks settled completion and lifetime obligations in CurrentClaims."
              if not participantsOk then
                  yield defect "Codata.AsyncFormations.Participants" key "The async formation lacks participant evidence for its carrier nodes."

          // A-01: AsyncActivation
          for KeyValue(key, row) in codata.AsyncActivations do
              let accountOk =
                  key = row.Site &&
                  body row.Site && body row.ResultTarget && body row.CompletionTarget &&
                  row.ResultTarget <> row.Site
              let formationOk =
                  row.Site <> row.Formation &&
                  codata.AsyncFormations.ContainsKey row.Formation &&
                  not (codata.AsyncFormations.ContainsKey row.Site)
              let allowedSubjects = [ row.Site; row.Formation; row.ResultTarget; row.CompletionTarget ]
              let obligationsOk =
                  not row.Obligations.IsEmpty &&
                  (List.distinct row.Obligations).Length = row.Obligations.Length &&
                  (row.Obligations |> List.forall (validSettledClaim allowedSubjects))
              let requiredNodes = [ row.Site; row.Formation; row.ResultTarget; row.CompletionTarget ]
              let participantsOk = validParticipants requiredNodes row.Participants
              if not accountOk then
                  yield defect "Codata.AsyncActivations.Account" key "The async activation row lacks its activation site, result target, or completion target."
              if not formationOk then
                  yield defect "Codata.AsyncActivations.Formation" key "The async activation lacks a distinct settled async formation carrier or conflates activation with formation."
              if not obligationsOk then
                  yield defect "Codata.AsyncActivations.Obligations" key "The async activation lacks settled activation obligations in CurrentClaims."
              if not participantsOk then
                  yield defect "Codata.AsyncActivations.Participants" key "The async activation lacks participant evidence for its activation site and formation."

          // A-02 + Farscape#220: AsyncSuspension
          for KeyValue(key, row) in codata.AsyncSuspensions do
              let accountOk =
                  key = row.Site &&
                  body row.Site && body row.Delimiter && body row.Continuation &&
                  body row.AwaitedSource && body row.BindResumeTarget &&
                  body row.CompletionTarget && body row.CleanupTarget &&
                  row.BindResumeTarget <> row.CleanupTarget &&
                  row.Site <> row.BindResumeTarget &&
                  row.Site <> row.CleanupTarget &&
                  row.AwaitedSource <> row.Site
              let protocolOk =
                  row.BindResumeTarget <> row.CleanupTarget &&
                  row.CompletionTarget <> row.BindResumeTarget &&
                  row.CompletionTarget <> row.CleanupTarget &&
                  row.Site <> row.BindResumeTarget &&
                  row.Site <> row.CleanupTarget &&
                  row.Site <> row.CompletionTarget
              let frameOpt =
                  match codata.AsyncFormations.TryFind row.Formation, codata.ContinuationFrames.TryFind row.Frame with
                  | Some formation, Some frame when formation.Frame = row.Frame && frame.Owner = row.Frame -> Some frame
                  | _ -> None
              let frameOk =
                  match frameOpt with
                  | Some frame -> List.contains row.StateOrdinal frame.ResumeStates
                  | None -> false
              let stateOrdinalOk =
                  row.StateOrdinal >= 0 &&
                  (codata.AsyncSuspensions.Values
                   |> Seq.filter (fun s -> s.Frame = row.Frame && s.StateOrdinal = row.StateOrdinal)
                   |> Seq.length) = 1
              let livenessOk =
                  (row.LiveSlots |> List.forall body) &&
                  (List.distinct row.LiveSlots).Length = row.LiveSlots.Length &&
                  (row.InitializedSlots |> Set.forall body) &&
                  (row.LiveSlots |> List.forall row.InitializedSlots.Contains) &&
                  (match frameOpt with
                   | Some frame ->
                       let declaredSlots = frame.Slots |> List.map _.Source |> Set.ofList
                       (row.LiveSlots |> List.forall declaredSlots.Contains) &&
                       (row.InitializedSlots |> Set.forall declaredSlots.Contains)
                   | None -> false)
              let allBorrowedLiveSlotsCovered =
                  row.LiveSlots |> List.forall (fun slotId ->
                      let requiredBackings = owningBackingRegionsForSlot slotId
                      requiredBackings.IsEmpty ||
                      (row.SpanningRetentions |> List.exists (fun ret ->
                          ret.Binding = slotId && List.contains ret.BackingRegion requiredBackings)))
              let retentionOk =
                  allBorrowedLiveSlotsCovered &&
                  (row.SpanningRetentions |> List.forall (fun ret ->
                      let backingRegionValid =
                          match backingRegionPremise ret.Binding ret.BackingRegion with
                          | Some releaseNodes ->
                              not (List.contains row.Site releaseNodes) &&
                              not (List.contains row.AwaitedSource releaseNodes) &&
                              not (List.contains row.BindResumeTarget releaseNodes) &&
                              not (List.contains ret.RetainedUntil releaseNodes)
                          | None -> false
                      let claimSubjects =
                          [ row.Site; row.Formation; row.Frame; ret.Binding; ret.BackingRegion; ret.RetainedUntil ]
                      body ret.Binding &&
                      body ret.RetainedUntil &&
                      (ret.InvalidatedBy |> List.forall body) &&
                      List.contains ret.Binding row.LiveSlots &&
                      row.InitializedSlots.Contains ret.Binding &&
                      backingRegionValid &&
                      ret.RetainedUntil <> row.Site &&
                      not (List.contains row.Site ret.InvalidatedBy) &&
                      not (List.contains row.AwaitedSource ret.InvalidatedBy) &&
                      not (List.contains row.BindResumeTarget ret.InvalidatedBy) &&
                      not (List.contains row.CompletionTarget ret.InvalidatedBy) &&
                      not (List.contains ret.RetainedUntil ret.InvalidatedBy) &&
                      not (List.contains ret.BackingRegion ret.InvalidatedBy) &&
                      validSettledClaim claimSubjects ret.RetirementCheck))
              let allowedSubjects =
                  [ row.Site; row.Formation; row.Frame; row.Delimiter; row.Continuation; row.AwaitedSource ]
                  @ row.LiveSlots
              let obligationsOk =
                  not row.Obligations.IsEmpty &&
                  (List.distinct row.Obligations).Length = row.Obligations.Length &&
                  (row.Obligations |> List.forall (validSettledClaim allowedSubjects))
              let retentionNodes =
                  row.SpanningRetentions
                  |> List.collect (fun ret -> [ ret.Binding; ret.BackingRegion; ret.RetainedUntil; ret.RetirementCheck ] @ ret.InvalidatedBy)
              let requiredNodes =
                  [ row.Site; row.Formation; row.Frame; row.Delimiter; row.Continuation
                    row.AwaitedSource; row.BindResumeTarget; row.CompletionTarget; row.CleanupTarget ]
                  @ row.LiveSlots
                  @ retentionNodes
              let participantsOk = validParticipants requiredNodes row.Participants
              if not accountOk then
                  yield defect "Codata.AsyncSuspensions.Account" key "The async suspension row lacks its delimiter, continuation, awaited source, or distinct bind/resume, completion, and cleanup targets."
              if not protocolOk then
                  yield defect "Codata.AsyncSuspensions.Protocol" key "The async suspension row conflates its bind/resume, completion, or cleanup protocol targets."
              if not frameOk then
                  yield defect "Codata.AsyncSuspensions.Frame" key "The async suspension lacks a valid formation frame reference or its state ordinal is absent from the frame's ResumeStates."
              if not stateOrdinalOk then
                  yield defect "Codata.AsyncSuspensions.StateOrdinal" key "The async suspension has a negative or duplicate state ordinal within its continuation frame."
              if not livenessOk then
                  yield defect "Codata.AsyncSuspensions.Liveness" key "The async suspension has an uninitialized or undeclared live frame slot across the suspension cut."
              if not retentionOk then
                  yield defect "Codata.AsyncSuspensions.Retention" key "A suspension-spanning binding or borrowed view lacks a valid backing-region lifetime premise or is invalidated across the suspension point."
              if not obligationsOk then
                  yield defect "Codata.AsyncSuspensions.Obligations" key "The async suspension lacks settled frame-liveness and continuation obligations in CurrentClaims."
              if not participantsOk then
                  yield defect "Codata.AsyncSuspensions.Participants" key "The async suspension lacks participant evidence for its continuation and frame nodes."

          // A-03: AsyncOrchestration
          for KeyValue(key, row) in codata.AsyncOrchestrations do
              let childSet = Set.ofList row.Children
              let accountOk =
                  key = row.Site &&
                  body row.Site && body row.JoinCondition && body row.ResultStorage && body row.LifetimeScope &&
                  not row.Children.IsEmpty &&
                  childSet.Count = row.Children.Length &&
                  (row.Children |> List.forall (fun c -> codata.AsyncFormations.ContainsKey c || codata.AsyncActivations.ContainsKey c))
              let capacityOk =
                  row.ResultCapacity > 0 &&
                  row.ResultCapacity = row.Children.Length &&
                  row.ElementStride > 0
              let orderingOk =
                  row.ResultOrdering.Length = row.Children.Length &&
                  (row.ResultOrdering |> List.map fst |> List.sort) = [ 0 .. row.Children.Length - 1 ] &&
                  (row.ResultOrdering |> List.map snd |> Set.ofList) = childSet &&
                  (List.distinct row.WorkDependencies).Length = row.WorkDependencies.Length &&
                  (row.WorkDependencies |> List.forall (fun (u, v) -> u <> v && childSet.Contains u && childSet.Contains v)) &&
                  workDependenciesAcyclic row.Children row.WorkDependencies &&
                  (match row.Mode with
                   | AsyncOrchestrationMode.Parallel -> true
                   | AsyncOrchestrationMode.Sequential ->
                       row.Children.Length <= 1 ||
                       (List.pairwise row.Children |> List.forall (fun edge -> List.contains edge row.WorkDependencies)))
              let allowedSubjects = [ row.Site; row.JoinCondition; row.ResultStorage; row.LifetimeScope ] @ row.Children
              let obligationsOk =
                  not row.SynchronizationObligations.IsEmpty &&
                  (List.distinct row.SynchronizationObligations).Length = row.SynchronizationObligations.Length &&
                  (row.SynchronizationObligations |> List.forall (validSettledClaim allowedSubjects))
              let requiredNodes = [ row.Site; row.JoinCondition; row.ResultStorage; row.LifetimeScope ] @ row.Children
              let participantsOk = validParticipants requiredNodes row.Participants
              if not accountOk then
                  yield defect "Codata.AsyncOrchestrations.Account" key "The async orchestration row lacks valid distinct child async computations, join condition, result storage, or lifetime scope."
              if not capacityOk then
                  yield defect "Codata.AsyncOrchestrations.Capacity" key "The async orchestration child count disagrees with its pre-settled result-storage capacity or has a non-positive element stride."
              if not orderingOk then
                  yield defect "Codata.AsyncOrchestrations.Ordering" key "The async orchestration lacks a deterministic bijection between child computations and result slots or violates its work-dependency ordering."
              if not obligationsOk then
                  yield defect "Codata.AsyncOrchestrations.Obligations" key "The async orchestration lacks settled join and synchronization obligations in CurrentClaims."
              if not participantsOk then
                  yield defect "Codata.AsyncOrchestrations.Participants" key "The async orchestration lacks participant evidence for its join, storage, and child nodes."

          // A-04: RegionAllocation (+ A-06 uncopied region escape check)
          for KeyValue(key, row) in codata.RegionAllocations do
              let accountOk =
                  key = row.Region &&
                  body row.Region && validSpacePlacement row.SpacePlacement && body row.LifetimeScope &&
                  row.LifetimeDepth > 0 &&
                  (row.AllocatedValues |> List.forall body) &&
                  (List.distinct row.AllocatedValues).Length = row.AllocatedValues.Length
              let extentOk =
                  row.ByteExtent > 0L &&
                  row.Capacity > 0L &&
                  row.ByteExtent <= row.Capacity &&
                  isPowerOfTwoInt row.Alignment
              let releaseOk =
                  not row.ScopeExitPaths.IsEmpty &&
                  not row.ScopeExitReleases.IsEmpty &&
                  (List.distinct row.ScopeExitPaths).Length = row.ScopeExitPaths.Length &&
                  (row.ScopeExitPaths |> List.forall body) &&
                  (row.ScopeExitReleases |> List.forall (fun (p, r) -> body p && body r && p <> row.Region && r <> row.Region)) &&
                  (row.ScopeExitReleases |> List.map fst |> List.distinct).Length = row.ScopeExitReleases.Length &&
                  (row.ScopeExitPaths |> List.forall (fun exitPath -> row.ScopeExitReleases |> List.exists (fun (p, _) -> p = exitPath))) &&
                  (row.ScopeExitReleases |> List.forall (fun (p, _) -> List.contains p row.ScopeExitPaths))
              let allowedSubjects =
                  [ row.Region; row.SpacePlacement; row.LifetimeScope ] @ row.AllocatedValues
              let obligationsOk =
                  not row.Obligations.IsEmpty &&
                  (List.distinct row.Obligations).Length = row.Obligations.Length &&
                  (row.Obligations |> List.forall (validSettledClaim allowedSubjects))
              let requiredNodes =
                  [ row.Region; row.SpacePlacement; row.LifetimeScope ]
                  @ row.ScopeExitPaths
                  @ (row.ScopeExitReleases |> List.map snd)
              let participantsOk = validParticipants requiredNodes row.Participants
              if not accountOk then
                  yield defect "Codata.RegionAllocations.Account" key "The region allocation row lacks its region identity, placement, positive lifetime depth, or valid allocated value nodes."
              if not extentOk then
                  yield defect "Codata.RegionAllocations.Extent" key "The region allocation has non-positive byte extent or capacity, extent exceeding capacity, or non-power-of-two alignment."
              if not releaseOk then
                  yield defect "Codata.RegionAllocations.Release" key "The region allocation lacks constructed scope-exit release edges covering every scope-exit path."
              if not obligationsOk then
                  yield defect "Codata.RegionAllocations.Obligations" key "The region allocation lacks settled capacity, alignment, and lifetime obligations in CurrentClaims."
              if not participantsOk then
                  yield defect "Codata.RegionAllocations.Participants" key "The region allocation lacks participant evidence for its region, placement, lifetime, and release nodes."
              for valId in row.AllocatedValues do
                  let escapesRegion =
                      match codata.Escapes.TryFind valId with
                      | Some(EscapeKind.EscapesViaReturn | EscapeKind.EscapesViaClosure _ | EscapeKind.EscapesViaByRef | EscapeKind.StaticLifetime) -> true
                      | _ -> false
                  if escapesRegion then
                      let hasCopyEndpoint =
                          codata.RegionCopyEndpoints.Values
                          |> Seq.exists (fun ep -> ep.SourceRegion = row.Region && ep.EscapingValue = valId)
                      if not hasCopyEndpoint then
                          yield defect "Codata.RegionAllocations.Escape" valId "A region-allocated value escapes its region scope via return, capture, or alias without a settled CopyOut/CopyTo endpoint contract."

          // A-05: RegionCallPassing
          for KeyValue(key, row) in codata.RegionCallPassings do
              let allocOpt = codata.RegionAllocations.TryFind row.Region
              let accountOk =
                  key = row.Site &&
                  body row.Site && body row.Call &&
                  row.ParameterOrdinal >= 0 &&
                  body row.CallerLifetimeScope && body row.CalleeLifetimeScope &&
                  (row.CalleeReleases |> List.forall body) &&
                  row.AllocationProvenance = row.Region &&
                  allocOpt.IsSome
              let regionReleaseNodes =
                  allocOpt
                  |> Option.map (fun r -> r.ScopeExitReleases |> List.map snd |> Set.ofList)
                  |> Option.defaultValue Set.empty
              let ownershipOk =
                  match row.Mode with
                  | RegionOwnershipMode.Borrowed ->
                      not row.PermitCalleeRelease &&
                      row.CalleeReleases.IsEmpty &&
                      not (regionReleaseNodes.Contains row.Call) &&
                      not (regionReleaseNodes.Contains row.Site)
                  | RegionOwnershipMode.Owned ->
                      row.PermitCalleeRelease &&
                      not row.CalleeReleases.IsEmpty &&
                      (List.distinct row.CalleeReleases).Length = row.CalleeReleases.Length
              let lifetimeOk =
                  let callerMatchesAlloc =
                      allocOpt |> Option.exists (fun r -> r.LifetimeScope = row.CallerLifetimeScope && r.LifetimeDepth = row.CallerLifetimeDepth)
                  row.CallerLifetimeDepth > 0 &&
                  row.CalleeLifetimeDepth > 0 &&
                  callerMatchesAlloc &&
                  (match row.Mode with
                   | RegionOwnershipMode.Borrowed ->
                       row.CalleeLifetimeDepth > row.CallerLifetimeDepth &&
                       row.CalleeLifetimeScope <> row.CallerLifetimeScope
                   | RegionOwnershipMode.Owned -> true)
              let allowedSubjects =
                  [ row.Site; row.Call; row.Region; row.CallerLifetimeScope; row.CalleeLifetimeScope ]
              let obligationsOk =
                  not row.Obligations.IsEmpty &&
                  (List.distinct row.Obligations).Length = row.Obligations.Length &&
                  (row.Obligations |> List.forall (validSettledClaim allowedSubjects))
              let requiredNodes =
                  [ row.Site; row.Call; row.Region; row.CallerLifetimeScope; row.CalleeLifetimeScope ]
                  @ row.CalleeReleases
              let participantsOk = validParticipants requiredNodes row.Participants
              if not accountOk then
                  yield defect "Codata.RegionCallPassings.Account" key "The region call-passing row lacks a valid call site, non-negative parameter ordinal, or settled region allocation provenance."
              if not ownershipOk then
                  yield defect "Codata.RegionCallPassings.Ownership" key "The region call-passing row violates Owned vs. Borrowed release discipline (a Borrowed region parameter cannot be released by the callee)."
              if not lifetimeOk then
                  yield defect "Codata.RegionCallPassings.Lifetime" key "The region call-passing row has a Borrowed region that outlives its caller region lifetime or disagrees with its allocation lifetime premise."
              if not obligationsOk then
                  yield defect "Codata.RegionCallPassings.Obligations" key "The region call-passing row lacks settled borrow/ownership obligations in CurrentClaims."
              if not participantsOk then
                  yield defect "Codata.RegionCallPassings.Participants" key "The region call-passing row lacks participant evidence for its call, region, and lifetime scopes."

          // A-06: RegionCopyEndpoint
          for KeyValue(key, row) in codata.RegionCopyEndpoints do
              let srcRegOpt = codata.RegionAllocations.TryFind row.SourceRegion
              let dstRegMatches (dstReg: RegionAllocation) =
                  dstReg.LifetimeScope = row.DestinationLifetimeScope &&
                  dstReg.LifetimeDepth = row.DestinationLifetimeDepth &&
                  dstReg.ByteExtent >= row.DestinationByteExtent &&
                  dstReg.Capacity >= row.DestinationCapacity &&
                  dstReg.Alignment >= row.DestinationAlignment &&
                  (List.contains row.DestinationStorage dstReg.AllocatedValues || row.DestinationStorage = dstReg.Region)
              let dstRegValid =
                  match row.Kind, row.DestinationRegion with
                  | RegionCopyKind.CopyOut, None -> true
                  | RegionCopyKind.CopyOut, Some dstId
                  | RegionCopyKind.CopyTo, Some dstId ->
                      match codata.RegionAllocations.TryFind dstId with
                      | Some dstReg -> dstRegMatches dstReg
                      | None -> false
                  | RegionCopyKind.CopyTo, None -> false
              let accountOk =
                  key = row.Site &&
                  body row.Site && body row.EscapingValue && body row.SourceView &&
                  body row.SourceLifetimeScope && body row.DestinationStorage && body row.DestinationLifetimeScope &&
                  dstRegValid &&
                  (match srcRegOpt with
                   | Some srcReg ->
                       List.contains row.EscapingValue srcReg.AllocatedValues &&
                       srcReg.LifetimeScope = row.SourceLifetimeScope &&
                       srcReg.LifetimeDepth = row.SourceLifetimeDepth &&
                       srcReg.ByteExtent >= row.SourceByteExtent &&
                       srcReg.Capacity = row.SourceCapacity &&
                       srcReg.Alignment = row.SourceAlignment
                   | None -> false)
              let capacityOk =
                  row.SourceByteExtent > 0L &&
                  row.SourceCapacity >= row.SourceByteExtent &&
                  row.DestinationByteExtent >= row.SourceByteExtent &&
                  row.DestinationCapacity >= row.SourceByteExtent &&
                  row.DestinationCapacity >= row.DestinationByteExtent
              let alignmentOk =
                  isPowerOfTwoInt row.SourceAlignment &&
                  isPowerOfTwoInt row.DestinationAlignment &&
                  row.DestinationAlignment >= row.SourceAlignment &&
                  row.DestinationAlignment % row.SourceAlignment = 0
              let dstNotInSrcRegion =
                  srcRegOpt |> Option.forall (fun srcReg -> not (List.contains row.DestinationStorage srcReg.AllocatedValues))
              let aliasingOk =
                  row.DestinationRegion <> Some row.SourceRegion &&
                  row.DestinationStorage <> row.SourceView &&
                  row.DestinationStorage <> row.EscapingValue &&
                  row.DestinationStorage <> row.SourceRegion &&
                  row.DestinationLifetimeScope <> row.SourceLifetimeScope &&
                  dstNotInSrcRegion
              let lifetimeOk =
                  row.SourceLifetimeDepth > 0 &&
                  row.DestinationLifetimeDepth > 0 &&
                  row.DestinationLifetimeDepth < row.SourceLifetimeDepth
              let allowedSubjects =
                  [ row.Site; row.EscapingValue; row.SourceRegion; row.SourceView; row.DestinationStorage ]
                  @ Option.toList row.DestinationRegion
              let obligationsOk =
                  validSettledClaim allowedSubjects row.EscapeDischargeObligation
              let requiredNodes =
                  [ row.Site; row.EscapingValue; row.SourceRegion; row.SourceView; row.SourceLifetimeScope
                    row.DestinationStorage; row.DestinationLifetimeScope ]
                  @ Option.toList row.DestinationRegion
              let participantsOk = validParticipants requiredNodes row.Participants
              if not accountOk then
                  yield defect "Codata.RegionCopyEndpoints.Account" key "The region copy endpoint lacks a valid source region, escaping value provenance, or CopyTo destination region."
              if not capacityOk then
                  yield defect "Codata.RegionCopyEndpoints.Capacity" key "The region copy endpoint has an undersized destination capacity or non-positive byte extent."
              if not alignmentOk then
                  yield defect "Codata.RegionCopyEndpoints.Alignment" key "The region copy endpoint has non-power-of-two or incompatible source and destination alignments."
              if not aliasingOk then
                  yield defect "Codata.RegionCopyEndpoints.Aliasing" key "The region copy endpoint aliases its source and destination regions, views, or lifetime scopes unsafely."
              if not lifetimeOk then
                  yield defect "Codata.RegionCopyEndpoints.Lifetime" key "The region copy endpoint lacks a destination lifetime premise that outlives the source region."
              if not obligationsOk then
                  yield defect "Codata.RegionCopyEndpoints.Obligations" key "The region copy endpoint lacks a settled escape-discharge obligation in CurrentClaims."
              if not participantsOk then
                  yield defect "Codata.RegionCopyEndpoints.Participants" key "The region copy endpoint lacks participant evidence for its source and destination endpoints." ]

    /// Every structural defect of the revision. The list is empty for a well-formed one.
    let check (revision: Revision) : IntegrityViolation list =
        let header =
            if revision.Header.Schema = Revision.Schema then []
            else
                [ { Part = "Header"; Node = None
                    Reason = sprintf "The revision conforms to contract version %d. This reader holds version %d." revision.Header.Schema Revision.Schema } ]
        let misfiled =
            revision.Nodes
            |> Map.toList
            |> List.filter (fun (key, node) -> node.Id <> key)
            |> List.map (fun (key, node) ->
                { Part = "Nodes"; Node = Some key
                  Reason = sprintf "The node filed under %d identifies itself as %d." (NodeId.value key) (NodeId.value node.Id) })
        let absent = roleAbsent revision
        let unrelated =
            related revision
            |> List.collect (fun (part, identities, table, held) ->
                identities
                |> List.distinct
                |> List.filter (fun identity -> not (held.Contains identity))
                |> List.map (fun identity ->
                    { Part = part; Node = Some identity
                      Reason = sprintf "Node %d is named by %s and has no row in %s." (NodeId.value identity) part table }))
        let disagreed =
            agreeing revision
            |> List.collect (fun (part, other, identities) ->
                identities
                |> List.map (fun identity ->
                    { Part = part; Node = Some identity
                      Reason = sprintf "The row of node %d in %s differs from its row in %s." (NodeId.value identity) part other }))
        header @ misfiled @ absent @ unrelated @ disagreed @ sourceReadings revision @ claims revision @ regions revision @
        callableRows revision @ numericRows revision @ memoryRows revision @ programStorageRows revision @ spatialRows revision @ startupRows revision @
        boundaryRows revision @ foreignResultRows revision @ artifactAccounts revision @ branchScopes revision @ stored revision @ incidence revision @ callableAggregates revision @ ordinaryDemand revision @ asyncAndRegionRows revision

    /// The first violations as one reason, for a reader that refuses the revision.
    let describe (violations: IntegrityViolation list) : string =
        let shown =
            violations
            |> List.truncate 8
            |> List.map (fun violation -> sprintf "%s: %s" violation.Part violation.Reason)
        let more =
            if violations.Length > shown.Length then [ sprintf "and %d more" (violations.Length - shown.Length) ] else []
        "The revision is not well formed.\n" + String.concat "\n" (shown @ more)
