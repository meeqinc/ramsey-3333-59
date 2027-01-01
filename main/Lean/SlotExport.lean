import RectWords

/-! Export signed-free sets of single and double signatures in belt order.
The first entry is the number of columns used, the second a binary
lower triangle in row order (0 for colour 2 and 1 for colour 3). -/
open Schur.Join.Rect.Slots

def slotDiagram (n v : Nat) : Nat := Id.run do
  let mut u := 0
  let mut k := 0
  for a in [:n] do
    for b in [:a] do
      let c := 1 + ((v >>> k) % 2)
      u := u ||| (c <<< (32*a+2*b)) ||| (c <<< (32*b+2*a))
      k := k+1
  return u

def distinctNumbers (l : List Nat) : List Nat :=
  (l.foldl (fun (h : Std.TreeSet Nat) a => h.insert a) ∅).toList

def slotLine (n v : Nat) (l : List Nat) : String :=
  String.intercalate " " ((n :: v :: l.length :: l).map toString)

def main : IO Unit := do
  for n in [3:6] do
    for v in [:2^(n*(n-1)/2)] do
      let u := slotDiagram n v
      let s := List.range n
      let a := distinctNumbers (singles u s)
      let b := distinctNumbers ((doubles u s).map fun (x,y,c) => 4*(243*x+y)+c)
      IO.println (slotLine n v (a.length :: (a ++ b)))
