module Fidelity.PHG.PhgBuilder

open System
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open ClefArena.GeneratedPlan
open ClefArena.SyntaxKinds
open Fidelity.PHG.PhgTypes

/// Flat binding entry in the zero-alloc lexical symbol table.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type internal LexEntry =
    val Hash: uint64
    val TokStart: int
    val TokLen: int
    val DefNodeId: int
    val PrevInBucket: int
    val BucketIdx: int
    new(hash, tokStart, tokLen, defNodeId, prevInBucket, bucketIdx) =
        { Hash = hash
          TokStart = tokStart
          TokLen = tokLen
          DefNodeId = defNodeId
          PrevInBucket = prevInBucket
          BucketIdx = bucketIdx }

/// Reusable scratch and output buffers for zero-allocation Fidelity.PHG construction.
type PhgWorkspace() =
    let mutable parent = GC.AllocateUninitializedArray<int> 1024
    let mutable scopeOwner = GC.AllocateUninitializedArray<int> 1024
    let mutable refTarget = GC.AllocateUninitializedArray<int> 1024
    let mutable firstChild = GC.AllocateUninitializedArray<int> 1024
    let mutable nextSibling = GC.AllocateUninitializedArray<int> 1024
    let mutable edges = GC.AllocateUninitializedArray<PhgEdge> 2048
    let mutable dfsStack = GC.AllocateUninitializedArray<int> 1024
    let mutable dfsState = GC.AllocateUninitializedArray<byte> 1024
    let mutable scopeMarks = GC.AllocateUninitializedArray<int> 1024
    let mutable buckets = Array.create 1024 -1
    let mutable entries = GC.AllocateUninitializedArray<LexEntry> 512

    member internal _.EnsureNodeCapacity(n: int) =
        if parent.Length < n then
            let cap = max n (parent.Length * 2)
            parent <- GC.AllocateUninitializedArray<int> cap
            scopeOwner <- GC.AllocateUninitializedArray<int> cap
            refTarget <- GC.AllocateUninitializedArray<int> cap
            firstChild <- GC.AllocateUninitializedArray<int> cap
            nextSibling <- GC.AllocateUninitializedArray<int> cap

    member internal _.EnsureEdgeCapacity(needed: int) =
        if edges.Length < needed then
            let cap = max needed (edges.Length * 2)
            let next = GC.AllocateUninitializedArray<PhgEdge> cap
            Array.Copy(edges, 0, next, 0, edges.Length)
            edges <- next

    member internal _.EnsureDfsCapacity(needed: int) =
        if dfsStack.Length < needed then
            let cap = max needed (dfsStack.Length * 2)
            let nextS = GC.AllocateUninitializedArray<int> cap
            let nextSt = GC.AllocateUninitializedArray<byte> cap
            let nextM = GC.AllocateUninitializedArray<int> cap
            Array.Copy(dfsStack, 0, nextS, 0, dfsStack.Length)
            Array.Copy(dfsState, 0, nextSt, 0, dfsState.Length)
            Array.Copy(scopeMarks, 0, nextM, 0, scopeMarks.Length)
            dfsStack <- nextS
            dfsState <- nextSt
            scopeMarks <- nextM

    member internal _.EnsureEntryCapacity(needed: int) =
        if entries.Length < needed then
            let cap = max needed (entries.Length * 2)
            let next = GC.AllocateUninitializedArray<LexEntry> cap
            Array.Copy(entries, 0, next, 0, entries.Length)
            entries <- next

    member internal _.Parent = parent
    member internal _.ScopeOwner = scopeOwner
    member internal _.RefTarget = refTarget
    member internal _.FirstChild = firstChild
    member internal _.NextSibling = nextSibling
    member internal _.Edges = edges
    member internal _.DfsStack = dfsStack
    member internal _.DfsState = dfsState
    member internal _.ScopeMarks = scopeMarks
    member internal _.Buckets = buckets
    member internal _.Entries = entries

let private emptyIntArray : int[] = Array.empty

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private spanEquals (src: byte[]) (s1: int) (l1: int) (s2: int) (l2: int) : bool =
    if l1 <> l2 then false
    else ReadOnlySpan<byte>(src, s1, l1).SequenceEqual(ReadOnlySpan<byte>(src, s2, l2))

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline private hashTok (src: byte[]) (start: int) (len: int) : uint64 =
    let mutable h = 14695981039346656037UL
    let endIdx = start + len
    let mutable i = start
    while i < endIdx do
        h <- (h ^^^ uint64 src.[i]) * 1099511628211UL
        i <- i + 1
    h

/// Core Fidelity.PHG builder implementing the 3 linear passes:
///   Pass 1: Structural edges + Parent[] + left-to-right FirstChild/NextSibling via Rocq childLayoutTable.
///   Pass 2: Reverse-postorder ScopeOwner[] via Rocq isScopeKindTable (PhgInvariants.reverse_postorder_scope_exact).
///   Pass 3: Iterative zero-alloc UTF-8 lexical Reference resolution (ExprIdent -> DefNodeId).
let private buildCore (a: ParseArena) (resolveRefs: bool) (ws: PhgWorkspace option) : PhgGraph =
    let nCount = a.NodeCount
    let nodes = a.Nodes
    let extra = a.Extra
    let tokens = a.Tokens
    let src = a.Source
    let fp = hashBytes64 (ReadOnlySpan<byte>(src, 0, src.Length))

    if nCount = 0 then
        PhgGraph(0, -1, emptyIntArray, emptyIntArray, emptyIntArray, Array.empty, 0, 0, 0, emptyIntArray, 0, fp)
    else
        let parent, scopeOwner, refTarget, firstChild, nextSibling =
            match ws with
            | Some w ->
                w.EnsureNodeCapacity(nCount)
                w.Parent, w.ScopeOwner, w.RefTarget, w.FirstChild, w.NextSibling
            | None ->
                GC.AllocateUninitializedArray<int> nCount,
                GC.AllocateUninitializedArray<int> nCount,
                GC.AllocateUninitializedArray<int> nCount,
                (if resolveRefs then GC.AllocateUninitializedArray<int> nCount else emptyIntArray),
                (if resolveRefs then GC.AllocateUninitializedArray<int> nCount else emptyIntArray)

        Array.Fill(parent, -1, 0, nCount)
        Array.Fill(refTarget, -1, 0, nCount)
        if resolveRefs then
            Array.Fill(firstChild, -1, 0, nCount)
            Array.Fill(nextSibling, -1, 0, nCount)

        let mutable edges =
            match ws with
            | Some w ->
                w.EnsureEdgeCapacity(max 16 nCount)
                w.Edges
            | None ->
                GC.AllocateUninitializedArray<PhgEdge>(max 16 (nCount + (nCount >>> 2)))
        let mutable edgeCount = 0

        let inline ensureEdge () =
            if edgeCount >= edges.Length then
                match ws with
                | Some w ->
                    w.EnsureEdgeCapacity(edges.Length * 2)
                    edges <- w.Edges
                | None ->
                    let next = GC.AllocateUninitializedArray<PhgEdge>(edges.Length * 2)
                    Array.Copy(edges, 0, next, 0, edgeCount)
                    edges <- next

        // Pass 1: Structural containment edges, Parent[], and CSR sibling links via Rocq childLayoutTable
        for i = 0 to nCount - 1 do
            let n = nodes.[i]
            let k = byte (n.Header &&& 0xFF)
            let layout = childLayoutTable.[int k]
            let mutable prevChild = -1

            let inline linkChild (child: int) (ord: int) =
                if child >= 0 && child < i && parent.[child] = -1 then
                    parent.[child] <- i
                    if resolveRefs then
                        if prevChild < 0 then firstChild.[i] <- child
                        else nextSibling.[prevChild] <- child
                        nextSibling.[child] <- -1
                        prevChild <- child
                    ensureEdge ()
                    edges.[edgeCount] <- PhgEdge(PhgEdgeClass.Structural, PhgEdgeRole.Child, ord, i, child, 1)
                    edgeCount <- edgeCount + 1

            match layout with
            | 0uy -> ()
            | 1uy -> linkChild n.Left 0
            | 2uy -> linkChild n.Right 0
            | 3uy ->
                linkChild n.Left 0
                linkChild n.Right 1
            | 4uy ->
                let start = n.Left
                let count = n.Right
                for j = 0 to count - 1 do
                    linkChild extra.[start + j] j
            | 5uy ->
                let start = n.Left
                let count = n.Right
                for j = 1 to count - 1 do
                    linkChild extra.[start + j] (j - 1)
            | _ ->
                // LayoutCustom (6uy): flag-dispatched ValDecl, PatLongIdent, PatConst, TypeParen
                let fl = byte ((n.Header >>> 8) &&& 0xFF)
                if k = NodeKind.PatLongIdent then
                    if fl = 1uy || fl = 2uy then
                        let start = n.Left
                        let count = n.Right
                        for j = 0 to count - 1 do
                            linkChild extra.[start + j] j
                elif k = NodeKind.TypeParen then
                    if fl = 1uy then
                        let start = n.Left
                        let count = n.Right
                        for j = 0 to count - 1 do
                            linkChild extra.[start + j] j
                    else
                        linkChild n.Left 0
                elif k = NodeKind.ValDecl then
                    if (fl &&& 192uy) <> 0uy then
                        let start = n.Left
                        let count = n.Right
                        for j = 0 to count - 1 do
                            linkChild extra.[start + j] j
                    else
                        linkChild n.Left 0
                        linkChild n.Right 1
                elif k = NodeKind.PatConst then
                    if fl = 0uy && n.Right >= 0 then
                        linkChild n.Right 0

        let structuralEdgeCount = edgeCount

        // Pass 2: Reverse-postorder ScopeOwner propagation (PhgInvariants.reverse_postorder_scope_exact)
        for i = nCount - 1 downto 0 do
            let p = parent.[i]
            if p < 0 then
                scopeOwner.[i] <- i
            else
                let pk = byte (nodes.[p].Header &&& 0xFF)
                scopeOwner.[i] <- if isScopeKindTable.[int pk] <> 0uy then p else scopeOwner.[p]

        // Pass 3: Iterative zero-alloc UTF-8 lexical EdgeClass.Reference resolution
        let mutable refEdgeCount = 0
        if resolveRefs && a.Root >= 0 && a.Root < nCount then
            let buckets =
                match ws with
                | Some w -> w.Buckets
                | None -> Array.create 1024 -1
            let bucketMask = buckets.Length - 1
            let mutable entries =
                match ws with
                | Some w -> w.Entries
                | None -> GC.AllocateUninitializedArray<LexEntry> 512
            let mutable entryCount = 0

            let mutable dfsStack =
                match ws with
                | Some w -> w.DfsStack
                | None -> GC.AllocateUninitializedArray<int> 512
            let mutable dfsState =
                match ws with
                | Some w -> w.DfsState
                | None -> GC.AllocateUninitializedArray<byte> 512
            let mutable scopeMarks =
                match ws with
                | Some w -> w.ScopeMarks
                | None -> GC.AllocateUninitializedArray<int> 512
            let mutable sp = 0

            let inline pushDfs (nodeId: int) (state: byte) (mark: int) =
                if sp >= dfsStack.Length then
                    match ws with
                    | Some w ->
                        w.EnsureDfsCapacity(dfsStack.Length * 2)
                        dfsStack <- w.DfsStack
                        dfsState <- w.DfsState
                        scopeMarks <- w.ScopeMarks
                    | None ->
                        let cap = dfsStack.Length * 2
                        let ns = GC.AllocateUninitializedArray<int> cap
                        let nst = GC.AllocateUninitializedArray<byte> cap
                        let nm = GC.AllocateUninitializedArray<int> cap
                        Array.Copy(dfsStack, 0, ns, 0, sp)
                        Array.Copy(dfsState, 0, nst, 0, sp)
                        Array.Copy(scopeMarks, 0, nm, 0, sp)
                        dfsStack <- ns; dfsState <- nst; scopeMarks <- nm
                dfsStack.[sp] <- nodeId
                dfsState.[sp] <- state
                scopeMarks.[sp] <- mark
                sp <- sp + 1

            let inline bindToken (tokIdx: int) (defNodeId: int) =
                if tokIdx >= 0 && tokIdx < a.TokenCount then
                    let t = tokens.[tokIdx]
                    if t.Kind = TokKind.Ident && t.Length > 0 then
                        let h = hashTok src t.Start t.Length
                        let bi = int h &&& bucketMask
                        let prev = buckets.[bi]
                        if entryCount >= entries.Length then
                            match ws with
                            | Some w ->
                                w.EnsureEntryCapacity(entries.Length * 2)
                                entries <- w.Entries
                            | None ->
                                let next = GC.AllocateUninitializedArray<LexEntry>(entries.Length * 2)
                                Array.Copy(entries, 0, next, 0, entryCount)
                                entries <- next
                        entries.[entryCount] <- LexEntry(h, t.Start, t.Length, defNodeId, prev, bi)
                        buckets.[bi] <- entryCount
                        entryCount <- entryCount + 1

            let inline lookupToken (tokIdx: int) : int =
                if tokIdx >= 0 && tokIdx < a.TokenCount then
                    let t = tokens.[tokIdx]
                    if t.Length > 0 then
                        let h = hashTok src t.Start t.Length
                        let mutable slot = buckets.[int h &&& bucketMask]
                        let mutable found = -1
                        while slot >= 0 && found < 0 do
                            let e = entries.[slot]
                            if e.Hash = h && spanEquals src e.TokStart e.TokLen t.Start t.Length then
                                found <- e.DefNodeId
                            else
                                slot <- e.PrevInBucket
                        found
                    else -1
                else -1

            let inline popEntriesTo (mark: int) =
                while entryCount > mark do
                    entryCount <- entryCount - 1
                    let e = entries.[entryCount]
                    buckets.[e.BucketIdx] <- e.PrevInBucket

            // Iterative pattern binder: walks a pattern subtree and registers all bound identifiers in the current scope.
            let bindPattern (patRoot: int) (defNodeOverride: int) =
                if patRoot >= 0 && patRoot < nCount then
                    let baseSp = sp
                    pushDfs patRoot 0uy 0
                    while sp > baseSp do
                        sp <- sp - 1
                        let p = dfsStack.[sp]
                        let pn = nodes.[p]
                        let pk = byte (pn.Header &&& 0xFF)
                        let defId = if defNodeOverride >= 0 then defNodeOverride else p
                        match pk with
                        | NodeKind.PatNamed ->
                            bindToken pn.Token defId
                        | NodeKind.PatOptionalVal ->
                            bindToken pn.Token defId
                        | NodeKind.PatLongIdent ->
                            let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                            if fl = 0uy && pn.Right = 1 then
                                bindToken extra.[pn.Left] defId
                            elif fl = 1uy || fl = 2uy then
                                // First child is head (constructor/function name), remaining children are argument patterns!
                                // For Binding head `let f x y = ...`, head `f` is bound in outer scope and args in inner scope;
                                // here we bind all sub-patterns for inner scope.
                                let start = pn.Left
                                let count = pn.Right
                                for j = count - 1 downto 1 do
                                    let ch = extra.[start + j]
                                    if ch >= 0 && ch < nCount then pushDfs ch 0uy 0
                                if count > 0 && defNodeOverride >= 0 then
                                    let head = extra.[start]
                                    if head >= 0 && head < nCount then pushDfs head 0uy 0
                        | NodeKind.PatAs ->
                            if pn.Right >= 0 && pn.Right < p then pushDfs pn.Right 0uy 0
                            if pn.Left >= 0 && pn.Left < p then pushDfs pn.Left 0uy 0
                        | NodeKind.PatTyped | NodeKind.PatParen ->
                            if pn.Left >= 0 && pn.Left < p then pushDfs pn.Left 0uy 0
                        | NodeKind.PatAttrib ->
                            if pn.Right >= 0 && pn.Right < p then pushDfs pn.Right 0uy 0
                        | NodeKind.PatCons | NodeKind.PatOr | NodeKind.PatAnds ->
                            if pn.Right >= 0 && pn.Right < p then pushDfs pn.Right 0uy 0
                            if pn.Left >= 0 && pn.Left < p then pushDfs pn.Left 0uy 0
                        | NodeKind.PatTuple | NodeKind.PatList | NodeKind.PatArray | NodeKind.PatRecord ->
                            let start = pn.Left
                            let count = pn.Right
                            for j = count - 1 downto 0 do
                                let ch = extra.[start + j]
                                if ch >= 0 && ch < p then pushDfs ch 0uy 0
                        | NodeKind.PatRecordField ->
                            if pn.Right >= 0 && pn.Right < p then pushDfs pn.Right 0uy 0
                        | _ -> ()

            // Extract and bind the primary name of a Binding's head pattern into the enclosing scope.
            let bindBindingName (bindingId: int) =
                let bn = nodes.[bindingId]
                if byte (bn.Header &&& 0xFF) = NodeKind.Binding && bn.Right >= 1 then
                    let headPat = extra.[bn.Left]
                    if headPat >= 0 && headPat < nCount then
                        let pn = nodes.[headPat]
                        let pk = byte (pn.Header &&& 0xFF)
                        match pk with
                        | NodeKind.PatNamed -> bindToken pn.Token bindingId
                        | NodeKind.PatLongIdent ->
                            let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                            if fl = 0uy && pn.Right >= 1 then
                                bindToken extra.[pn.Left + pn.Right - 1] bindingId
                            elif (fl = 1uy || fl = 2uy) && pn.Right >= 1 then
                                let head = extra.[pn.Left]
                                if head >= 0 && head < nCount then
                                    let hn = nodes.[head]
                                    let hk = byte (hn.Header &&& 0xFF)
                                    if hk = NodeKind.PatNamed then bindToken hn.Token bindingId
                                    elif hk = NodeKind.PatLongIdent && byte ((hn.Header >>> 8) &&& 0xFF) = 0uy && hn.Right >= 1 then
                                        bindToken extra.[hn.Left + hn.Right - 1] bindingId
                        | _ -> bindPattern headPat bindingId

            // Bind parameters of a function Binding (`let f x y = ...`) into the Binding's inner scope.
            let bindBindingParams (bindingId: int) =
                let bn = nodes.[bindingId]
                if byte (bn.Header &&& 0xFF) = NodeKind.Binding && bn.Right >= 1 then
                    let headPat = extra.[bn.Left]
                    if headPat >= 0 && headPat < nCount then
                        let pn = nodes.[headPat]
                        if byte (pn.Header &&& 0xFF) = NodeKind.PatLongIdent then
                            let fl = byte ((pn.Header >>> 8) &&& 0xFF)
                            if fl = 1uy || fl = 2uy then
                                for j = 1 to pn.Right - 1 do
                                    bindPattern extra.[pn.Left + j] -1

            // Helper: push children of node `u` onto DFS stack in reverse order so they pop left-to-right.
            let inline pushChildren (u: int) =
                let mutable c = firstChild.[u]
                if c >= 0 then
                    let startSp = sp
                    while c >= 0 do
                        pushDfs c 0uy 0
                        c <- nextSibling.[c]
                    // Reverse [startSp .. sp - 1] in place so first child is on top of stack
                    let mutable lo = startSp
                    let mutable hi = sp - 1
                    while lo < hi do
                        let tmp = dfsStack.[lo]
                        dfsStack.[lo] <- dfsStack.[hi]
                        dfsStack.[hi] <- tmp
                        lo <- lo + 1
                        hi <- hi - 1

            // Run iterative DFS from a.Root.
            // State 0uy = Enter node, State 1uy = Exit scope (pop lexical entries to scopeMarks[sp]),
            // State 2uy = Post-Binding (register non-rec binding name into enclosing scope after RHS finishes).
            pushDfs a.Root 0uy 0
            while sp > 0 do
                sp <- sp - 1
                let u = dfsStack.[sp]
                let st = dfsState.[sp]
                if st = 1uy then
                    popEntriesTo scopeMarks.[sp]
                elif st = 2uy then
                    bindBindingName u
                else
                    let n = nodes.[u]
                    let k = byte (n.Header &&& 0xFF)
                    match k with
                    | NodeKind.ExprIdent ->
                        let target = lookupToken n.Token
                        if target >= 0 then
                            refTarget.[u] <- target
                            ensureEdge ()
                            let role = if target > u then PhgEdgeRole.RecBindRef else PhgEdgeRole.LexicalRef
                            edges.[edgeCount] <- PhgEdge(PhgEdgeClass.Reference, role, 0, target, u, 1)
                            edgeCount <- edgeCount + 1
                            refEdgeCount <- refEdgeCount + 1

                    | NodeKind.LetDecl | NodeKind.RequireDecl | NodeKind.ProveDecl ->
                        let isRec = (byte ((n.Header >>> 8) &&& 0xFF) &&& 1uy) <> 0uy
                        if isRec then
                            for j = 0 to n.Right - 1 do
                                bindBindingName extra.[n.Left + j]
                        // Visit each binding; if non-rec, register its name in enclosing scope AFTER its RHS
                        for j = n.Right - 1 downto 0 do
                            let bId = extra.[n.Left + j]
                            if bId >= 0 && bId < nCount then
                                if not isRec then pushDfs bId 2uy 0
                                pushDfs bId 0uy 0

                    | NodeKind.ValDecl ->
                        let fl = byte ((n.Header >>> 8) &&& 0xFF)
                        if (fl &&& 64uy) <> 0uy && n.Right >= 5 then
                            pushDfs u 1uy entryCount
                            let headPat = extra.[n.Left]
                            if headPat >= 0 && headPat < nCount then
                                let hn = nodes.[headPat]
                                let hfl = byte ((hn.Header >>> 8) &&& 0xFF)
                                if byte (hn.Header &&& 0xFF) = NodeKind.PatLongIdent && (hfl = 1uy || hfl = 2uy) then
                                    for j = 1 to hn.Right - 1 do
                                        bindPattern extra.[hn.Left + j] -1
                            for j = n.Right - 1 downto 4 do
                                let cid = extra.[n.Left + j]
                                if cid >= 0 && cid < nCount then pushDfs cid 0uy 0
                        else
                            pushChildren u

                    | NodeKind.ExprLetOrUse | NodeKind.ExprLetBang ->
                        // Extra[start .. start+count-2] are Bindings, Extra[start+count-1] is `in` body
                        let isRec = (byte ((n.Header >>> 8) &&& 0xFF) &&& 1uy) <> 0uy
                        pushDfs u 1uy entryCount // Exit scope after body
                        if n.Right >= 1 then
                            let bodyId = extra.[n.Left + n.Right - 1]
                            if bodyId >= 0 && bodyId < nCount then pushDfs bodyId 0uy 0
                        if isRec then
                            for j = 0 to n.Right - 2 do
                                bindBindingName extra.[n.Left + j]
                        for j = n.Right - 2 downto 0 do
                            let bId = extra.[n.Left + j]
                            if bId >= 0 && bId < nCount then
                                if not isRec then pushDfs bId 2uy 0
                                pushDfs bId 0uy 0

                    | NodeKind.Binding ->
                        // Inner scope for function parameters; RHS is extra.[start + 1]
                        pushDfs u 1uy entryCount
                        bindBindingParams u
                        if n.Right >= 2 then
                            let rhsId = extra.[n.Left + 1]
                            if rhsId >= 0 && rhsId < nCount then pushDfs rhsId 0uy 0

                    | NodeKind.ExprLambda ->
                        // Extra[start .. start+count-2] are parameter patterns, Extra[start+count-1] is body
                        pushDfs u 1uy entryCount
                        for j = 0 to n.Right - 2 do
                            bindPattern extra.[n.Left + j] -1
                        if n.Right >= 1 then
                            let bodyId = extra.[n.Left + n.Right - 1]
                            if bodyId >= 0 && bodyId < nCount then pushDfs bodyId 0uy 0

                    | NodeKind.ExprMatchClause ->
                        let fl = byte ((n.Header >>> 8) &&& 0xFF)
                        if fl = 1uy then
                            // Container of match clauses
                            pushChildren u
                        else
                            // Single clause: Extra[start] = pattern, Extra[start+1] = guard (-1 or expr), Extra[start+2] = body
                            pushDfs u 1uy entryCount
                            if n.Right >= 1 then bindPattern extra.[n.Left] -1
                            if n.Right >= 3 then
                                let bodyId = extra.[n.Left + 2]
                                if bodyId >= 0 && bodyId < u then pushDfs bodyId 0uy 0
                            if n.Right >= 2 then
                                let guardId = extra.[n.Left + 1]
                                if guardId >= 0 && guardId < u then pushDfs guardId 0uy 0

                    | NodeKind.ExprFor ->
                        // Extra[start] = loop var token, [start+1] = startExpr, [start+2] = endExpr, [start+3] = body
                        pushDfs u 1uy entryCount
                        if n.Right >= 4 then
                            let bodyId = extra.[n.Left + 3]
                            if bodyId >= 0 && bodyId < nCount then pushDfs bodyId 0uy 0
                        if n.Right >= 1 then bindToken extra.[n.Left] u
                        if n.Right >= 3 then
                            let endId = extra.[n.Left + 2]
                            if endId >= 0 && endId < nCount then pushDfs endId 0uy 0
                        if n.Right >= 2 then
                            let startId = extra.[n.Left + 1]
                            if startId >= 0 && startId < nCount then pushDfs startId 0uy 0

                    | NodeKind.ExprForEach ->
                        // Extra[start] = pat, [start+1] = sourceExpr, [start+2] = body
                        pushDfs u 1uy entryCount
                        if n.Right >= 3 then
                            let bodyId = extra.[n.Left + 2]
                            if bodyId >= 0 && bodyId < nCount then pushDfs bodyId 0uy 0
                        if n.Right >= 1 then bindPattern extra.[n.Left] -1
                        if n.Right >= 2 then
                            let srcId = extra.[n.Left + 1]
                            if srcId >= 0 && srcId < nCount then pushDfs srcId 0uy 0

                    | NodeKind.NestedModule ->
                        let nameTok = n.Header >>> 16
                        bindToken nameTok u
                        pushDfs u 1uy entryCount
                        pushChildren u

                    | NodeKind.TypeDefn ->
                        // Extra[start] = type name ExprLongIdent, register last segment
                        if n.Right >= 1 then
                            let nameNodeId = extra.[n.Left]
                            if nameNodeId >= 0 && nameNodeId < nCount then
                                let nn = nodes.[nameNodeId]
                                if byte (nn.Header &&& 0xFF) = NodeKind.ExprLongIdent && nn.Right >= 1 then
                                    bindToken extra.[nn.Left + nn.Right - 1] u
                        pushChildren u

                    | _ ->
                        if isScopeKindTable.[int k] <> 0uy then
                            pushDfs u 1uy entryCount
                        pushChildren u

            // Clean up any remaining entries in pooled buckets (always O(remaining), guarantees clean reuse!)
            popEntriesTo 0

        PhgGraph(
            nCount,
            a.Root,
            parent,
            scopeOwner,
            refTarget,
            edges,
            edgeCount,
            structuralEdgeCount,
            refEdgeCount,
            emptyIntArray,
            0,
            fp
        )

/// Build a complete Fidelity.PHG (Structural + ScopeOwner + Lexical Reference edges) from a ParseArena.
let build (a: ParseArena) : PhgGraph =
    buildCore a true None

/// Build a complete Fidelity.PHG using a pooled PhgWorkspace (near-zero allocation).
let buildWith (ws: PhgWorkspace) (a: ParseArena) : PhgGraph =
    buildCore a true (Some ws)

/// Build only the Structural + ScopeOwner skeleton (skipping lexical Reference resolution).
let buildStructuralOnly (a: ParseArena) : PhgGraph =
    buildCore a false None

/// Build only the Structural + ScopeOwner skeleton using a pooled PhgWorkspace.
let buildStructuralOnlyWith (ws: PhgWorkspace) (a: ParseArena) : PhgGraph =
    buildCore a false (Some ws)
