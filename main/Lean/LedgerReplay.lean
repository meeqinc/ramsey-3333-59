import LedgerTrace
import LiveFeed

/-! Check coordinates and a regenerated LRAT proof for the same input.
Only print the accepted coordinates after an empty clause has been
derived. A subsequent multiset comparison checks coverage. -/
open Schur Schur.Encoding Schur.Join.Source.Ledger

def readCoordinate (line : String) (mode anchor : Nat) : IO Coordinate := do
  let e::x::y::t ← ints line | throw (IO.userError "missing coordinates")
  let (z,t) ← if mode == 5 || mode == 6 then do
    let z::p := t | throw (IO.userError "missing Z size")
    pure (z,p)
  else pure (14,t)
  unless t.length == 59 do throw (IO.userError "wrong label count")
  return ⟨(mode,e,x,y,z),anchor,t.toArray⟩

def compareKeys (name : String) : IO Unit := do
  let h ← IO.getStdin
  let mut actual : List Key := []
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let [t,e,x,y,z] ← ints line | throw (IO.userError "bad key")
    actual := (t,e,x,y,z) :: actual
  let expected ← match name with
    | "4" => pure four
    | "5" => pure five
    | "p" => pure solo
    | "nm" => pure (marked 16)
    | "x" => pure (marked 15)
    | _ => throw (IO.userError "unknown family")
  unless same actual expected do
    throw (IO.userError s!"key mismatch: got {actual.length} expected {expected.length}")
  IO.println s!"COVER {name} {actual.length}"

def main (args : List String) : IO Unit := do
  if let ["compare",name] := args then return ← compareKeys name
  let [enc,input,task] := args | throw (IO.userError "expected encoding, input, coordinates")
  let some mode := enc.toNat? | throw (IO.userError "bad encoding number")
  let g ← IO.FS.Handle.mk input .read
  let (i,n,M,N,B) ← fromStream (.ofHandle g)
  unless n == 59 && (← g.getLine).isEmpty do throw (IO.userError "wrong input")
  let f ← IO.FS.Handle.mk task .read
  let [t,a,num] ← ints (← f.getLine) | throw (IO.userError "expected family, anchor, count")
  unless num > 0 do throw (IO.userError "empty coordinate file")
  let mut accepted := #[]
  for _ in [:num] do
    let u ← readCoordinate (← f.getLine) t a
    unless u.ok M B do throw (IO.userError s!"bad coordinate {repr u.key}")
    accepted := accepted.push u.key
  unless (← f.getLine).isEmpty do throw (IO.userError "trailing coordinate")
  let some F := Live.build n (domains N) B mode | throw (IO.userError "failed to build CNF")
  let (bytes,total) ← checkStream F
  IO.println s!"PASS {i} {F.clauses.size} {bytes} {total}"
  for (k,e,x,y,z) in accepted do IO.println s!"{k} {e} {x} {y} {z}"

