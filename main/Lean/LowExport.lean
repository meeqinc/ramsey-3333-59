import MixedTickets

open Schur Schur.Sixteen Schur.Fourteen Schur.Join.Rect Schur.Join.Rect.Half
open Schur.Join.Rect.Profile

def emit64 (b : ByteArray) (k : Nat) : ByteArray := Id.run do
  let mut a := b
  for i in [:8] do a := a.push ((k >>> (i*8)).toUInt8)
  return a

def outSet (h : IO.FS.Stream) (s : Std.HashSet Nat) : IO Unit := do
  let mut data := emit64 ByteArray.empty s.size
  for i in s do
    if i ≥ 2^64 then throw (IO.userError "word too long")
    data := emit64 data i
  h.write data

def tables := (List.range 651).map fun i =>
  let t := named i
  (t,palette t)

def exportLow (h : IO.FS.Stream) (line : String) : IO Unit := do
  let header := ((line.splitOn " ").drop 1).map fun k => k.toNat?.getD 9999
  let n := header[0]?.getD 0
  let y := header[1]?.getD 2
  let u := if y=0 then U else T
  let C := header.drop 3
  unless (n=15 || n=16) && y<2 && C.length=5 && C.all (· < n) && decide C.Nodup do
    throw (IO.userError "malformed sample")
  let mut count := 0
  let mut pairs : Std.HashSet Nat := ∅
  let mut tr : Std.HashSet Nat := ∅
  let mut sq : Std.HashSet Nat := ∅
  let mut fi : Std.HashSet Nat := ∅
  for (v,p) in tables do
    for m in putAll p u (starts [14,15]) C do
      count := count+1
      let S := m.map Prod.snd
      for k in pairKeys v S do pairs := pairs.insert k
      for (len,k) in manyKeys v S do
        match len with
        | 3 => tr := tr.insert k
        | 4 => sq := sq.insert k
        | 5 => fi := fi.insert k
        | _ => throw (IO.userError "wrong size")
  h.write (emit64 (header.foldl emit64 ByteArray.empty) count)
  outSet h pairs
  outSet h tr
  outSet h sq
  outSet h fi
  h.flush

def main (args : List String) : IO Unit := do
  let [src] := args | throw (IO.userError "request list needed")
  let h ← IO.getStdout
  let data ← IO.FS.readFile src
  for line in data.splitOn "\n" do
    if !line.isEmpty then exportLow h line
