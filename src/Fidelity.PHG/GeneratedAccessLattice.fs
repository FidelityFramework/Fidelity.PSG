// Derived from ClefSpec.Semantics.AccessLattice (.artifacts/extracted/access_lattice.ml).
// Do not hand-edit: verified by clef-lang-spec `extraction-drift-gate` (kind: access-lattice).
module Fidelity.PHG.GeneratedAccessLattice

open System.Runtime.CompilerServices

/// 2-bit QF_BV access permission bitmasks matching ClefSpec.Semantics.AccessLattice.AccessMask:
///   bit 0 = canRead, bit 1 = canWrite.
module AccessMaskBits =
    let [<Literal>] Neither   = 0uy // 00: { canRead = false; canWrite = false }
    let [<Literal>] ReadOnly  = 1uy // 01: { canRead = true;  canWrite = false }
    let [<Literal>] WriteOnly = 2uy // 10: { canRead = false; canWrite = true  }
    let [<Literal>] ReadWrite = 3uy // 11: { canRead = true;  canWrite = true  }

/// Proved 4x4 Option 3 conversion table (AccessLattice.canConvert fromPerm toPerm = accLe toPerm fromPerm).
/// Indexed by `(int fromMask <<< 2) ||| int toMask`. Narrowing only: 1uy = permitted, 0uy = rejected (CCS8022).
let accessCanConvertTable : byte[] = [|
    1uy; 0uy; 0uy; 0uy; // from Neither
    1uy; 1uy; 0uy; 0uy; // from ReadOnly
    1uy; 0uy; 1uy; 0uy; // from WriteOnly
    1uy; 1uy; 1uy; 1uy  // from ReadWrite
|]

/// Proved 4x4 transitive projection table (AccessLattice.projectPerm parent child = accMeet parent child).
/// Indexed by `(int parentMask <<< 2) ||| int childMask`. Deep ReadOnly never widens to writable.
let accessProjectPermTable : byte[] = [|
    0uy; 0uy; 0uy; 0uy; // parent Neither
    0uy; 1uy; 0uy; 1uy; // parent ReadOnly  (ReadOnly /\ ReadWrite = ReadOnly)
    0uy; 0uy; 2uy; 2uy; // parent WriteOnly
    0uy; 1uy; 2uy; 3uy  // parent ReadWrite
|]

/// Proved injective embedding from Farscape BoundaryAccessTag (0..2) to 2-bit AccessMaskBits (1..3)
/// (WorkspaceBridge.boundary_access_embedding_injective).
let boundaryAccessToMaskTable : byte[] = [| 1uy; 2uy; 3uy |]

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline canConvertMask (fromMask: byte) (toMask: byte) : bool =
    if fromMask < 4uy && toMask < 4uy then
        accessCanConvertTable.[(int fromMask <<< 2) ||| int toMask] = 1uy
    else false

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline projectPermMask (parentMask: byte) (childMask: byte) : byte =
    if parentMask < 4uy && childMask < 4uy then
        accessProjectPermTable.[(int parentMask <<< 2) ||| int childMask]
    else AccessMaskBits.Neither

[<MethodImpl(MethodImplOptions.AggressiveInlining)>]
let inline boundaryAccessToMask (accessTag: byte) : byte =
    if accessTag < 3uy then boundaryAccessToMaskTable.[int accessTag]
    else AccessMaskBits.Neither
