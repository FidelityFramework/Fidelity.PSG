namespace Fidelity.PSG

/// The published materialized-literal NUL sentinel proof. This module owns the checked
/// SMT-LIB vocabulary, the participant roles of one sentinel obligation, and the
/// expression-level parse of a delivered sentinel block. Every value here is stored data
/// read with closed Result outcomes; no file, process, or ambient state is touched.
module LiteralSentinelProof =

    /// Each coordinate and the observed byte has its own variable. The
    /// conclusion ties all three to the address of this literal's terminator.
    let sentinelFields anchor (entry: int, offset: int, observedEntry: int, observedOffset: int, observedByte: byte) =
        [ anchor + "_entry", 32, int64 observedEntry, int64 entry
          anchor + "_offset", 32, int64 observedOffset, int64 offset
          anchor + "_byte", 8, int64 observedByte, 0L ]

    /// Published participant roles and anchor-qualified formula variables for a
    /// materialized literal sentinel obligation (matching `sentinelFields anchor`).
    let sentinelParticipantRoles (anchor: string) : (string * string) list =
        [ "storage_entry", anchor + "_entry"
          "terminator_offset", anchor + "_offset"
          "observed_byte", anchor + "_byte" ]

    /// The formula variables each published role carries in the sentinel query.
    let sentinelRoleVariables (anchor: string) : string list =
        sentinelParticipantRoles anchor |> List.map snd

    let sentinelTerms anchor observation =
        let fields = sentinelFields anchor observation
        let equals variable width value =
            let literal = if width = 8 then sprintf "#x%02x" (byte value) else sprintf "#x%08x" (uint32 value)
            sprintf "(= %s %s)" variable literal
        let declarations = fields |> List.map (fun (v, w, _, _) -> sprintf "(declare-const %s (_ BitVec %d))" v w)
        let premises = fields |> List.map (fun (v, w, observed, _) -> sprintf "(assert %s)" (equals v w observed))
        let clauses = fields |> List.map (fun (v, w, _, expected) -> equals v w expected)
        declarations, premises, clauses

    let sentinelMissingVariables (anchor: string) (_observation: int * int * int * int * byte) (clauses: seq<string>) : string list =
        let finish token names =
            if List.isEmpty token then names else Set.add (List.rev token) names
        let read (token, names) character =
            match character with
            | ' ' | '\t' | '\n' | '\r' | '(' | ')' -> [], finish token names
            | _ -> character :: token, names
        let token, names = String.concat " " clauses |> Seq.fold read ([], Set.empty)
        let complete = finish token names
        sentinelRoleVariables anchor |> List.choose (fun name ->
            if Set.contains (Seq.toList name) complete then None else Some name)

    let sentinelPremisesQuery anchor observation =
        let declarations, premises, _ = sentinelTerms anchor observation
        String.concat "\n" (["(set-logic QF_BV)"; sprintf "(declare-const %s Bool)" anchor] @ declarations @ premises @ ["(check-sat)"; "(reset)"])

    let sentinelClauseQueries anchor observation =
        let declarations, _, clauses = sentinelTerms anchor observation
        clauses |> List.mapi (fun index clause ->
            let query = String.concat "\n" (
                ["(set-logic QF_BV)"; sprintf "(declare-const %s Bool)" anchor] @ declarations @
                [sprintf "(assert (= %s %s))" anchor clause; sprintf "(assert (not %s))" anchor; "(check-sat)"; "(reset)"])
            index, clause, query)

    /// Checked clauses extracted from a materialized literal sentinel SMT-LIB block.
    type ParsedSentinelBlock = {
        Clauses: string list
        MatchesExpected: bool
    }

    type private SentinelToken =
        | LParen
        | RParen
        | Word of string

    type private SentinelSExpr =
        | Atom of string
        | Form of SentinelSExpr list

    /// Parse and validate a complete materialized literal sentinel SMT-LIB block
    /// (both flat source form and straight-line MLIR-exported `let` form) without
    /// regular expressions or host CLR string APIs.
    let parseSentinelSmtBlock
        (anchor: string)
        (observation: int * int * int * int * byte)
        (block: string)
        : Result<ParsedSentinelBlock, string> =
        let isSpace c = c = ' ' || c = '\t' || c = '\n' || c = '\r'
        let rec skipComment i =
            if i >= block.Length then i
            elif block[i] = '\n' then i + 1
            else skipComment (i + 1)
        let rec scanAtom i =
            if i >= block.Length then i
            else
                let c = block[i]
                if isSpace c || c = '(' || c = ')' || c = ';' then i
                else scanAtom (i + 1)
        let rec tokenize i acc =
            if i >= block.Length then List.rev acc
            else
                let c = block[i]
                if isSpace c then tokenize (i + 1) acc
                elif c = ';' then tokenize (skipComment (i + 1)) acc
                elif c = '(' then tokenize (i + 1) (LParen :: acc)
                elif c = ')' then tokenize (i + 1) (RParen :: acc)
                else
                    let stop = scanAtom (i + 1)
                    tokenize stop (Word block[i .. stop - 1] :: acc)
        let rec parseExpr tokens =
            match tokens with
            | [] -> Error "Unexpected end of sentinel SMT-LIB block."
            | RParen :: _ -> Error "Unexpected closing parenthesis in sentinel SMT-LIB block."
            | Word w :: rest -> Ok (Atom w, rest)
            | LParen :: rest -> parseList rest []
        and parseList tokens acc =
            match tokens with
            | [] -> Error "Unbalanced parentheses in sentinel SMT-LIB block."
            | RParen :: rest -> Ok (Form (List.rev acc), rest)
            | _ ->
                parseExpr tokens
                |> Result.bind (fun (expr, rest) -> parseList rest (expr :: acc))
        let rec parseForms tokens acc =
            match tokens with
            | [] -> Ok (List.rev acc)
            | RParen :: _ -> Error "Unexpected closing parenthesis in sentinel SMT-LIB block."
            | Word _ :: _ -> Error "Unexpected top-level atom in sentinel SMT-LIB block."
            | LParen :: _ ->
                parseExpr tokens
                |> Result.bind (fun (expr, rest) -> parseForms rest (expr :: acc))
        let rec render = function
            | Atom w -> w
            | Form items -> "(" + (items |> List.map render |> String.concat " ") + ")"
        let rec subst env = function
            | Atom name -> Map.tryFind name env |> Option.defaultValue (Atom name)
            | Form items -> Form (List.map (subst env) items)
        let rec containsLet = function
            | Atom "let" -> true
            | Atom _ -> false
            | Form items -> List.exists containsLet items
        let rec unwrapLet env = function
            | Form [ Atom "let"; Form bindings; body ] when not bindings.IsEmpty ->
                let rec bindAll acc = function
                    | [] -> Ok acc
                    | Form [ Atom name; value ] :: rest ->
                        bindAll (Map.add name (subst env value) acc) rest
                    | _ -> Error "Unsupported let binding shape in sentinel assertion."
                bindAll env bindings
                |> Result.bind (fun nextEnv -> unwrapLet nextEnv body)
            | expr ->
                let expanded = subst env expr
                if containsLet expanded then Error "Unexpected nested let binding in sentinel assertion."
                else Ok expanded
        let declarations, _, expected = sentinelTerms anchor observation
        let expectedPremiseBodies =
            sentinelFields anchor observation
            |> List.map (fun (v, w, observed, _) ->
                let literal = if w = 8 then sprintf "#x%02x" (byte observed) else sprintf "#x%08x" (uint32 observed)
                sprintf "(= %s %s)" v literal)
        let requiredSymbols = Set.ofList (anchor :: sentinelRoleVariables anchor)
        let expectedDeclarations =
            List.sort (sprintf "(declare-const %s Bool)" anchor :: declarations)
        let expectedTail = [ "(check-sat)"; "(reset)" ]
        let rec collectFreeAtoms bound acc = function
            | Atom name ->
                if Set.contains name bound then acc else Set.add name acc
            | Form [ Atom "let"; Form bindings; inner ] ->
                let accAfterValues, nextBound =
                    bindings
                    |> List.fold (fun (seen, bnd) item ->
                        match item with
                        | Form [ Atom name; value ] -> collectFreeAtoms bound seen value, Set.add name bnd
                        | other -> collectFreeAtoms bound seen other, bnd) (acc, bound)
                collectFreeAtoms nextBound accAfterValues inner
            | Form items -> List.fold (collectFreeAtoms bound) acc items
        let rec containsAssert = function
            | [] -> false
            | Form (Atom "assert" :: _) :: _ -> true
            | _ :: rest -> containsAssert rest
        parseForms (tokenize 0 []) []
        |> Result.bind (fun forms ->
            // Validate execution order strictly while admitting both grouped-header source form
            // and per-field interleaved MLIR-exported form (#43):
            // 1. (set-logic QF_BV) first,
            // 2. declarations and assertions before (check-sat), with every sentinel symbol
            //    declared before any assertion (including unused let-binding RHS) that references it,
            // 3. exact trailing (check-sat) followed by (reset).
            match forms with
            | Form [ Atom "set-logic"; Atom "QF_BV" ] :: afterLogic ->
                let rec walkBody declared declForms asserts = function
                    | (Form (Atom "declare-const" :: Atom name :: _) as decl) :: rest ->
                        if Set.contains name declared then
                            Error "Sentinel SMT-LIB inventory differs from its checked logic, anchor, declarations, or solver framing."
                        else
                            walkBody (Set.add name declared) (render decl :: declForms) asserts rest
                    | Form [ Atom "assert"; body ] :: rest ->
                        unwrapLet Map.empty body
                        |> Result.bind (fun unwrapped ->
                            walkBody declared declForms ((body, unwrapped, declared) :: asserts) rest)
                    | Form (Atom "assert" :: _) :: _ ->
                        Error "Malformed assert command in sentinel SMT-LIB block."
                    | rest ->
                        Ok (List.rev declForms, List.rev asserts, rest)
                walkBody Set.empty [] [] afterLogic
                |> Result.bind (fun (declForms, checkedAsserts, tailForms) ->
                    let tail = List.map render tailForms
                    if tail <> expectedTail then
                        if containsAssert tailForms then
                            Error "Sentinel SMT-LIB inventory differs from its checked logic, anchor, declarations, or solver framing."
                        else
                            Error "Sentinel SMT-LIB block must conclude with (check-sat) followed by (reset) after all assertions."
                    elif List.sort declForms <> expectedDeclarations then
                        Error "Sentinel SMT-LIB inventory differs from its checked logic, anchor, declarations, or solver framing."
                    else
                        let rec checkDeclareBeforeUse = function
                            | [] -> Ok ()
                            | (rawBody, _, declaredAtAssert) :: rest ->
                                let referenced = collectFreeAtoms Set.empty Set.empty rawBody
                                let undeclared =
                                    Set.intersect referenced requiredSymbols
                                    |> Set.filter (fun name -> not (Set.contains name declaredAtAssert))
                                match Set.toList undeclared with
                                | missing :: _ ->
                                    Error (sprintf "Sentinel SMT-LIB assertion references '%s' before its declaration." missing)
                                | [] -> checkDeclareBeforeUse rest
                        checkDeclareBeforeUse checkedAsserts
                        |> Result.bind (fun () ->
                            match checkedAsserts |> List.map (fun (_, unwrapped, _) -> unwrapped) with
                            | [ entryPremise; offsetPremise; bytePremise; definition; negated ] ->
                                let observedBodies = [ render entryPremise; render offsetPremise; render bytePremise ]
                                if observedBodies <> expectedPremiseBodies then
                                    Error "Sentinel SMT-LIB premises differ from the checked storage coordinates or observed byte."
                                elif negated <> Form [ Atom "not"; Atom anchor ] then
                                    Error "Sentinel SMT-LIB block lacks its exact negated anchor assertion."
                                else
                                    match definition with
                                    | Form [ Atom "="; Atom anchorName; conclusion ] when anchorName = anchor ->
                                        match conclusion with
                                        | Form (Atom "and" :: items) ->
                                            if items.IsEmpty then Error "Sentinel SMT-LIB conclusion conjunction is empty."
                                            else
                                                let clauses = List.map render items
                                                Ok { Clauses = clauses; MatchesExpected = (clauses = expected) }
                                        | single ->
                                            let clauses = [ render single ]
                                            Ok { Clauses = clauses; MatchesExpected = (clauses = expected) }
                                    | _ -> Error "Sentinel SMT-LIB block lacks its exact anchored conclusion definition."
                            | _ -> Error "Sentinel SMT-LIB block lacks its exact premise, definition, and refutation assertions."))
            | _ ->
                Error "Sentinel SMT-LIB inventory differs from its checked logic, anchor, declarations, or solver framing.")
