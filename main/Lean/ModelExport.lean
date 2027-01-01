import ColumnModels
/-! Unreduced column models. Export a labelled complete graph on the
remaining sites, with no reliance on the automorphisms used by C++. -/
open Schur Schur.Join.Rect.Slots Schur.Sixteen

def diagram (n v : Nat) : Nat := Id.run do
  let mut u := 0
  let mut k := 0
  for a in [:n] do
    for b in [:a] do
      let c := 1 + ((v >>> k) % 2)
      u := u ||| (c <<< (32*a+2*b)) ||| (c <<< (32*b+2*a))
      k := k+1
  return u

def allSites (h : IO.FS.Stream) (n v : Nat) : IO Unit := do
  let t := diagram n v
  let m := models t (List.range n)
  h.putStrLn s!"{n} {v} {m.length}"
  for (a,p) in m do
    let b := free p
    unless b.length+n=16 do throw (IO.userError "bad model")
    let xs := b.map fun i => label a p i
    let edges := b.flatMap fun i => ((b.filter (· != i)).map fun j => xInk a i j)
    h.putStrLn (String.intercalate " " ((b.length :: (xs ++ edges)).map toString))

def main : IO Unit := do
  let h ← IO.getStdout
  for n in [3:6] do
    for v in [:2^(n*(n-1)/2)] do allSites h n v
  h.flush
