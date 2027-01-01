import LedgerWitness
import SourceParse

/-! Exhaustive coordinate check. Only a key whose witness was
accepted by the formal checker enters the comparison. The SAT
refutations of the corresponding inputs are a separate obligation. -/
open Schur Schur.Join.Source.Ledger

def familyKeys (s : String) : IO (List Key) := do
  match s with
  | "nm" => return marked 16
  | "x" => return marked 15
  | "p" => return solo
  | "4" => return four
  | "5" => return five
  | _ => throw (IO.userError "expected nm, p, x, 5 or 4")

def readKeys (h : IO.FS.Stream) : IO (Nat × List Key) := do
  let mut total := 0
  let mut actual := []
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let [mode,a,count] ← ints line | throw (IO.userError "expected mode, anchor, count")
    let (i,n,M,_,B) ← fromStream h
    unless n == 59 && count > 0 do throw (IO.userError "bad order or empty batch")
    for _ in [:count] do
      let e::x::y::t ← ints (← h.getLine) | throw (IO.userError "expected coordinates")
      let (z,t) ← if mode == 5 || mode == 6 then do
        let nz::rest := t | throw (IO.userError "missing group size")
        pure (nz,rest)
      else pure (14,t)
      unless t.length == 59 do throw (IO.userError "expected permutation of order 59")
      let labels := t.toArray
      let key : Key := (mode,e,x,y,z)
      unless admit key a (fun u => labels[u]?.getD 59) M B do
        throw (IO.userError s!"bad witness in {i} at {repr key}, anchor {a}")
      actual := key :: actual
    total := total+1
  return (total,actual)

def testKeys : IO Unit := do
  for s in ["nm","x","5","4","p"] do
    let ks ← familyKeys s
    let a::b::t := ks | throw (IO.userError "small key list")
    let (m,e,x,y,z) := a
    let p : Key := (m,e,x,y,z+1)
    unless a != b && same ks.reverse ks && !same (b::t) ks && !same (a::a::t) ks &&
        !same (p::b::t) ks && !same (a::ks) ks do
      throw (IO.userError s!"unexpected comparison for {s}")
    IO.println s!"{s} {ks.length} reverse=equal deletion=fail replacement=fail resize=fail extra=fail"

def main (args : List String) : IO Unit := do
  if args == ["test"] then return ← testKeys
  let [s] := args | throw (IO.userError "one family required")
  let expected ← familyKeys s
  let (count,actual) ← readKeys (← IO.getStdin)
  unless same actual expected do
    throw (IO.userError s!"coordinate mismatch for {s}: got {actual.length}, expected {expected.length}")
  IO.println s!"PASS {count} {actual.length}"
