import ChoiceCNF

/-! Parse the domains and choices used in the recorded instances.
A bare graph is supplied with an extra line containing zero. -/
open Schur Schur.Encoding Schur.Encoding.Augmented

def ints (s : String) : IO (List Nat) := do
  (s.trimAscii.toString.splitOn " ").mapM fun x =>
    match x.toNat? with
    | .some v => pure v
    | .none => throw (IO.userError "bad input")

def fromStream (h : IO.FS.Stream) : IO (Nat × Nat × Mat × Mat × List Choice) := do
  let [id,n,k] ← ints (← h.getLine) | throw (IO.userError "bad header")
  unless n == 59 || n == 60 do throw (IO.userError "bad order")
  let mut db := Array.replicate (n*n) (15 : Nat)
  for _ in [:k] do
    let [y,x,m] ← ints (← h.getLine) | throw (IO.userError "bad row")
    if !(y < x && x < n && 0 < m && m < 15 && db[x*n+y]? == some 15) then
      throw (IO.userError s!"bad edge {y} {x} {m}")
    db := db.set! (x*n+y) m
  let D : Domains := fun x y =>
    if y < x then (List.range 4).filter (fun c => db[x*n+y]!.testBit c) else []
  let M := table n D
  let N := reduce n 5 M
  let R := domains N
  let [count] ← ints (← h.getLine) | throw (IO.userError "need options")
  let mut next := bound n
  let mut groups := #[]
  for _ in [:count] do
    let [num] ← ints (← h.getLine) | throw (IO.userError "need group")
    unless 0 < num do throw (IO.userError "empty group")
    let mut opts := #[]
    for _ in [:num] do
      let [len] ← ints (← h.getLine) | throw (IO.userError "need length")
      unless 0 < len do throw (IO.userError "empty option")
      let tag := next
      next := next + 1
      let mut facts := #[]
      for _ in [:len] do
        let [a,b,c] ← ints (← h.getLine) | throw (IO.userError "need edge")
        let x := max a b
        let y := min a b
        unless y < x && x < n && c < 4 do throw (IO.userError "bad fact")
        facts := facts.push (Fact.mk x y c next)
        unless (R x y).contains c do next := next + 1
      opts := opts.push (OptionRow.mk tag facts.toList)
    groups := groups.push (Choice.mk opts.toList next)
    if num == 1 then next := next + 1
  return (id,n,M,N,groups.toList)

