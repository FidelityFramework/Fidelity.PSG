module Fidelity.PHG.PhgTypes

open System
open System.Runtime.CompilerServices
open System.Runtime.InteropServices

/// EdgeClass values aligned 1-to-1 with Fidelity.PSG.EdgeClass.
module PhgEdgeClass =
    let [<Literal>] Structural = 0uy
    let [<Literal>] Reference  = 1uy
    let [<Literal>] Provenance = 2uy
    let [<Literal>] Obligation = 3uy
    let [<Literal>] Suspension = 4uy
    let [<Literal>] Evaluation = 5uy
    let [<Literal>] Demand     = 6uy
    let [<Literal>] Range      = 7uy
    let [<Literal>] Boundary   = 8uy
    let [<Literal>] Spatial    = 9uy
    let [<Literal>] Reactive   = 10uy

/// EdgeRole codes for Fidelity.PHG hyperedges.
module PhgEdgeRole =
    let [<Literal>] Child      = 0uy
    let [<Literal>] LexicalRef = 1uy
    let [<Literal>] TypeRef    = 2uy
    let [<Literal>] ScopeDecl  = 3uy
    let [<Literal>] OpenImport = 4uy
    let [<Literal>] AttrTarget  = 5uy
    let [<Literal>] RecBindRef    = 6uy
    let [<Literal>] Capture       = 7uy
    let [<Literal>] BakerOrigin   = 8uy
    let [<Literal>] CallableFlow  = 9uy
    let [<Literal>] DemandOperand = 10uy
    let [<Literal>] RegionMember  = 11uy
    let [<Literal>] ObligationSite = 12uy
    let [<Literal>] BoundaryCount       = 13uy
    let [<Literal>] BoundaryOwner       = 14uy
    let [<Literal>] BoundaryInvalidator = 15uy
    let [<Literal>] BoundaryRelease     = 16uy
    let [<Literal>] BoundaryCallbackCtx = 17uy
    let [<Literal>] BoundaryCompanion   = 18uy
    let [<Literal>] ReactiveSource      = 19uy
    let [<Literal>] ReactiveObserver    = 20uy
    let [<Literal>] ReactiveOwnerScope  = 21uy
    let [<Literal>] ReactiveCleanup     = 22uy
    let [<Literal>] ContDelimiter       = 23uy

/// Flat 16-byte hyperedge struct (4 x int32), mirroring ordered-source multi-way hyperedges.
/// When SrcCount = 1, SrcStart holds the single source NodeId directly (zero indirection).
/// When SrcCount > 1, SrcStart indexes into PhgGraph.EdgeSources[SrcStart .. SrcStart + SrcCount).
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PhgEdge =
    val ClassRoleOrd: int // bits 0..7: EdgeClass, bits 8..15: Role, bits 16..31: Ordinal
    val Target: int       // Target NodeId (dense 0..SyntaxNodeCount-1)
    val SrcStart: int     // Single source NodeId (SrcCount = 1) or EdgeSources offset (SrcCount > 1)
    val SrcCount: int     // Number of ordered participant sources
    new(edgeClass: byte, role: byte, ordinal: int, target: int, srcStart: int, srcCount: int) =
        { ClassRoleOrd = int edgeClass ||| (int role <<< 8) ||| ((ordinal &&& 0xFFFF) <<< 16)
          Target = target
          SrcStart = srcStart
          SrcCount = srcCount }
    member inline this.EdgeClass : byte = byte (this.ClassRoleOrd &&& 0xFF)
    member inline this.Role : byte = byte ((this.ClassRoleOrd >>> 8) &&& 0xFF)
    member inline this.Ordinal : int = (this.ClassRoleOrd >>> 16) &&& 0xFFFF

/// Standalone Struct-of-Arrays Program HyperGraph (Fidelity.PHG).
/// Zero dependency on Clef.Compiler.Service; dense NodeIds 0..SyntaxNodeCount-1 preserve
/// ParseArena's child-before-parent postorder invariant.
[<Struct>]
type PhgGraph =
    val SyntaxNodeCount: int
    val Root: int
    val Parent: int[]
    val ScopeOwner: int[]
    val RefTarget: int[]
    val Edges: PhgEdge[]
    val EdgeCount: int
    val StructuralEdgeCount: int
    val ReferenceEdgeCount: int
    val EdgeSources: int[]
    val EdgeSourceCount: int
    val SourceFingerprint: uint64
    new(syntaxNodeCount, root, parent, scopeOwner, refTarget, edges, edgeCount, structuralEdgeCount, referenceEdgeCount, edgeSources, edgeSourceCount, sourceFingerprint) =
        { SyntaxNodeCount = syntaxNodeCount
          Root = root
          Parent = parent
          ScopeOwner = scopeOwner
          RefTarget = refTarget
          Edges = edges
          EdgeCount = edgeCount
          StructuralEdgeCount = structuralEdgeCount
          ReferenceEdgeCount = referenceEdgeCount
          EdgeSources = edgeSources
          EdgeSourceCount = edgeSourceCount
          SourceFingerprint = sourceFingerprint }

    /// Total live bytes of the SoA hypergraph representation.
    member this.LiveBytes : int =
        this.SyntaxNodeCount * 12 + this.EdgeCount * 16 + this.EdgeSourceCount * 4

/// Fast 64-bit FNV-1a hash over a UTF-8 byte span (zero allocation).
[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let hashBytes64 (span: ReadOnlySpan<byte>) : uint64 =
    let mutable h = 14695981039346656037UL
    for i = 0 to span.Length - 1 do
        h <- (h ^^^ uint64 span.[i]) * 1099511628211UL
    h
