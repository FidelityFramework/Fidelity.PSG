module Fidelity.PSG.Tests.SerializationDeterminismTests

open System
open Xunit
open Fidelity.PSG

let private limits : Binary.Limits =
    { MaxBytes = 4 * 1024 * 1024; MaxCollectionLength = 10000; MaxDepth = 128
      MaxStringBytes = 1024 * 1024; MaxBigIntegerBytes = 4096; MaxValues = 1000000 }

let private bytesEqual (left: byte array) (right: byte array) =
    left.Length = right.Length && (Seq.zip left right |> Seq.forall (fun (a, b) -> a = b))

let private capture (revision: Revision) : byte array =
    match Binary.encode limits revision with
    | Result.Ok bytes -> bytes
    | Result.Error error -> failwithf "Serialization refused: %A" error

let private decodeCapture (bytes: byte array) : Revision =
    match Binary.decode limits bytes with
    | Result.Ok revision -> revision
    | Result.Error error -> failwithf "Capture did not decode: %A" error

let private revisionWithSourceMetadata (name: string) : Revision =
    { Revision.empty "schema-62-producer" with
        SourceReadings =
            { WitnessSourceReadings.empty with
                ContextHeaders =
                    Map.ofList [ (NodeId 1, { Identity = NodeId 1; Name = name; Ports = Map.empty }) ] } }

[<Fact>]
let ``two Binary.encode calls on the same revision are byte identical`` () =
    let revision = revisionWithSourceMetadata "lib/libc"
    let first = capture revision
    let second = capture revision
    Assert.True(first.Length > 0)
    Assert.Equal(first.Length, second.Length)
    Assert.True(bytesEqual first second)

[<Fact>]
let ``decoding a capture and re-encoding it reproduces the same bytes`` () =
    let revision = revisionWithSourceMetadata "lib/libc"
    let original = capture revision
    let decoded = decodeCapture original
    Assert.Equal(revision, decoded)
    let recaptured = capture decoded
    Assert.True(bytesEqual original recaptured)
    Assert.True(bytesEqual recaptured (capture decoded))

[<Fact>]
let ``a single stored field difference changes the capture`` () =
    let unaltered = revisionWithSourceMetadata "lib/libc"
    let changed = { unaltered with ObligationQuery = "(check-sat)" }
    Assert.NotEqual(unaltered, changed)
    Assert.False(bytesEqual (capture unaltered) (capture changed))
    Assert.True(bytesEqual (capture changed) (capture changed))
