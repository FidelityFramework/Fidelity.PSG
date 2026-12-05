module Fidelity.PHG.PhgReactiveStore

open System
open System.Runtime.InteropServices
open Fidelity.PHG.GeneratedRanvierPlan

/// Reactive primitive operation tags lowered onto the Ranvier engine.
module PhgReactiveOpKind =
    let [<Literal>] SignalCreate    = 0uy
    let [<Literal>] SignalGet       = 1uy
    let [<Literal>] SignalSet       = 2uy
    let [<Literal>] MemoCreate      = 3uy
    let [<Literal>] MemoGet         = 4uy
    let [<Literal>] EffectCreate    = 5uy
    let [<Literal>] BatchRun        = 6uy
    let [<Literal>] UntrackRun      = 7uy
    let [<Literal>] OwnerCreateRoot        = 8uy
    let [<Literal>] OwnerDispose           = 9uy
    let [<Literal>] OwnerOnCleanup         = 10uy
    let [<Literal>] AsyncCreate            = 11uy
    let [<Literal>] AsyncGet               = 12uy
    let [<Literal>] AsyncSetPending        = 13uy
    let [<Literal>] AsyncSetReady          = 14uy
    let [<Literal>] AsyncSetFailed         = 15uy
    let [<Literal>] BoundaryCreate         = 16uy
    let [<Literal>] BoundaryGet            = 17uy
    let [<Literal>] MemoCreateOn           = 18uy
    let [<Literal>] EffectCreateOn         = 19uy
    let [<Literal>] MemoTableCreate        = 20uy
    let [<Literal>] MemoTableGet           = 21uy
    let [<Literal>] MemoTableRemove        = 22uy
    let [<Literal>] MemoTableCount         = 23uy
    let [<Literal>] MemoTableResidentCount = 24uy
    let [<Literal>] SignalUpdate           = 25uy
    let [<Literal>] EffectCreateWithCleanup = 26uy
    let [<Literal>] EffectDetach           = 27uy
    let [<Literal>] StoreCreate            = 28uy
    let [<Literal>] StoreState             = 29uy
    let [<Literal>] StoreSetState          = 30uy
    let [<Literal>] StoreSubscribe         = 31uy
    let [<Literal>] IncrementalComp        = 32uy

module PhgReactiveSiteFlags =
    let [<Literal>] None            = 0uy
    let [<Literal>] InStaticCycle   = 1uy
    let [<Literal>] IsApplicative   = 2uy
    let [<Literal>] HasCustomCutoff = 4uy

/// Flat value-type record for a reactive primitive site in the PHG.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgReactiveSite =
    val SiteNodeG: int
    val BindingNodeG: int
    val FnTargetG: int
    val ReactiveKind: byte // RanvierNodeKind (0=Signal, 1=Memo, 2=Effect, 255=Combinator/Scope)
    val OpKind: byte       // PhgReactiveOpKind
    val StaticRank: int    // >= 0 if statically acyclic, -1 if cyclic/unranked
    val InStaticCycle: byte
    new(siteNodeG, bindingNodeG, fnTargetG, reactiveKind, opKind, staticRank, inStaticCycle) =
        { SiteNodeG = siteNodeG
          BindingNodeG = bindingNodeG
          FnTargetG = fnTargetG
          ReactiveKind = reactiveKind
          OpKind = opKind
          StaticRank = staticRank
          InStaticCycle = inStaticCycle }
    member inline this.HasCycle : bool = (this.InStaticCycle &&& PhgReactiveSiteFlags.InStaticCycle) <> 0uy
    member inline this.IsApplicative : bool = (this.InStaticCycle &&& PhgReactiveSiteFlags.IsApplicative) <> 0uy
    member inline this.HasCustomCutoff : bool = (this.InStaticCycle &&& PhgReactiveSiteFlags.HasCustomCutoff) <> 0uy

/// Directed static dependency edge (`SourceSiteIdx -> ObserverSiteIdx`) discovered by PHG analysis.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgReactiveDepEdge =
    val SourceSiteIdx: int
    val ObserverSiteIdx: int
    val ReadSiteNodeG: int
    new(sourceSiteIdx, observerSiteIdx, readSiteNodeG) =
        { SourceSiteIdx = sourceSiteIdx
          ObserverSiteIdx = observerSiteIdx
          ReadSiteNodeG = readSiteNodeG }

/// Flat Struct-of-Arrays Ranvier reactive graph store carried inside `PhgRevision`.
/// Zero allocations (`PhgReactiveStore.Empty`) for non-reactive Clef programs.
[<Struct>]
type PhgReactiveStore =
    val Sites: PhgReactiveSite[]
    val SiteCount: int
    val DepEdges: PhgReactiveDepEdge[]
    val DepEdgeCount: int
    val StaticCycleCount: int
    val SignalCount: int
    val MemoCount: int
    val EffectCount: int
    val OwnerRootCount: int
    new(sites, siteCount, depEdges, depEdgeCount, staticCycleCount, signalCount, memoCount, effectCount, ownerRootCount) =
        { Sites = sites
          SiteCount = siteCount
          DepEdges = depEdges
          DepEdgeCount = depEdgeCount
          StaticCycleCount = staticCycleCount
          SignalCount = signalCount
          MemoCount = memoCount
          EffectCount = effectCount
          OwnerRootCount = ownerRootCount }

    static member Empty =
        PhgReactiveStore(Array.empty, 0, Array.empty, 0, 0, 0, 0, 0, 0)

    member this.HasReactiveGraph : bool = this.SiteCount > 0

/// Compute static topological ranks via Kahn's algorithm over discovered static reactive edges.
/// Any reactive node with remaining in-degree > 0 after Kahn's sweep lies on (or downstream of) a static cycle.
let computeStaticTopology (sites: PhgReactiveSite[]) (siteCount: int) (edges: PhgReactiveDepEdge[]) (edgeCount: int) : int =
    if siteCount = 0 || edgeCount = 0 then 0
    else
        let inDeg = Array.zeroCreate<int> siteCount
        for e = 0 to edgeCount - 1 do
            let obs = edges.[e].ObserverSiteIdx
            if obs >= 0 && obs < siteCount then
                inDeg.[obs] <- inDeg.[obs] + 1
        let queue = Array.zeroCreate<int> siteCount
        let ranks = Array.create siteCount -1
        let mutable qHead = 0
        let mutable qTail = 0
        for i = 0 to siteCount - 1 do
            if inDeg.[i] = 0 then
                queue.[qTail] <- i
                qTail <- qTail + 1
                ranks.[i] <- 0
        let mutable visited = 0
        while qHead < qTail do
            let u = queue.[qHead]
            qHead <- qHead + 1
            visited <- visited + 1
            let ru = ranks.[u]
            for e = 0 to edgeCount - 1 do
                if edges.[e].SourceSiteIdx = u then
                    let v = edges.[e].ObserverSiteIdx
                    if v >= 0 && v < siteCount then
                        if ru + 1 > ranks.[v] then ranks.[v] <- ru + 1
                        inDeg.[v] <- inDeg.[v] - 1
                        if inDeg.[v] = 0 then
                            queue.[qTail] <- v
                            qTail <- qTail + 1
        let mutable cycCount = 0
        for i = 0 to siteCount - 1 do
            let s = sites.[i]
            let isCyc = inDeg.[i] > 0
            if isCyc then cycCount <- cycCount + 1
            let nextFlags =
                (s.InStaticCycle &&& ~~~PhgReactiveSiteFlags.InStaticCycle) |||
                (if isCyc then PhgReactiveSiteFlags.InStaticCycle else 0uy)
            sites.[i] <- PhgReactiveSite(s.SiteNodeG, s.BindingNodeG, s.FnTargetG, s.ReactiveKind, s.OpKind, (if isCyc then -1 else ranks.[i]), nextFlags)
        cycCount

/// Self-check that the Rocq-extracted Ranvier transition tables satisfy core invariants.
let verifyExtractedTables () : bool =
    // 1. Saturated memo is a fixed point of markDirty with ForwardCheck=false
    let satMemo = stepMarkDirty RanvierNodeKind.Memo RanvierFreshness.Dirty false false false false
    let okSatMemo =
        (satMemo &&& RanvierOutcomeBits.FreshMask) = RanvierFreshness.Dirty &&
        (satMemo &&& RanvierOutcomeBits.ForwardCheck) = 0uy &&
        isNodeSaturated RanvierNodeKind.Memo RanvierFreshness.Dirty false false false false
    // 2. Clean memo marked dirty transitions to Dirty and forwards Check
    let cleanMemo = stepMarkDirty RanvierNodeKind.Memo RanvierFreshness.Clean false false false false
    let okCleanMemo =
        (cleanMemo &&& RanvierOutcomeBits.FreshMask) = RanvierFreshness.Dirty &&
        (cleanMemo &&& RanvierOutcomeBits.ForwardCheck) <> 0uy
    // 3. Disposed effect ignores marks and never enqueues
    let dispEff = stepMarkDirty RanvierNodeKind.Effect RanvierFreshness.Clean false true false false
    let okDispEff =
        (dispEff &&& RanvierOutcomeBits.EnqueueEffect) = 0uy &&
        isNodeSaturated RanvierNodeKind.Effect RanvierFreshness.Clean false true false false
    // 4. Status join lattice (B19) and Boundary isolation
    let okStatus =
        joinStatus RanvierStatus.Ready RanvierStatus.Pending = RanvierStatus.Pending &&
        joinStatus RanvierStatus.Pending RanvierStatus.Failed = RanvierStatus.Pending &&
        joinStatus RanvierStatus.Failed RanvierStatus.Pending = RanvierStatus.Failed &&
        resolveBoundaryStatus true true RanvierStatus.Pending = RanvierStatus.Ready &&
        resolveBoundaryStatus true true RanvierStatus.Failed = RanvierStatus.Ready &&
        resolveBoundaryStatus true false RanvierStatus.Failed = RanvierStatus.Failed &&
        resolveBoundaryStatus false true RanvierStatus.Pending = RanvierStatus.Pending
    okSatMemo && okCleanMemo && okDispEff && okStatus
