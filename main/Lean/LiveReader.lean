import LiveFeed
open Schur Schur.Live Schur.Encoding

def readInput (name : String) (mode : Nat) : IO (Nat × Std.Sat.CNF Nat) := do
  let h ← IO.FS.Handle.mk name .read
  let (i,n,_,N,B) ← fromStream (.ofHandle h)
  unless (← h.getLine).isEmpty do throw (IO.userError "unexpected additional input")
  let some F := Live.build n (domains N) B mode | throw (IO.userError "bad encoding")
  return (i,F)

def main (args : List String) : IO Unit := do
  let [kind,name] := args | throw (IO.userError "expected mode (0,1,2) and input file")
  let some mode := kind.toNat? | throw (IO.userError "expected numeric mode")
  let (i,F) ← readInput name mode
  let (bytes,total) ← checkStream F
  IO.println s!"PASS {i} {F.clauses.size} {bytes} {total}"
