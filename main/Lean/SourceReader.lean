import SourceParse
import SourceVariable

/-! Run the proved input checks on an original input and the coordinates
of each placement it claims to cover. No proof log is read by this
executable. Counts are audited independently by the caller. -/
open Schur Schur.Encoding Schur.Encoding.Augmented Schur.Join
open Schur.Join.Board Schur.Join.Source

def trouble (K : Grid) (M : Mat) : IO Unit := do
  for x in [:59] do
    for y in [:x] do
      if !(colors K x y).all (fun c => (domains M x y).contains c) then
        IO.eprintln s!"edge {x} {y}, derived {colors K x y}, input {domains M x y}"
        return

def runFixed (m : Tables) (u v f : Nat → Nat) (a : Nat) (M : Mat)
    (B : List Choice) : IO Bool := do
  if checkFixed m u v f a M B then return true
  let K := base m u v 14 f
  let H := internal m u v 14
  let Z := zStar K m f 14
  let W := stars K H f (firstW m 14) 14 m.rest.length a 0 1 2
  IO.eprintln s!"permutation {permOK f}, known {known H (firstW m 14) m.rest.length}, domains {eachDomain K M}"
  trouble K M
  for b in B do
    IO.eprintln s!"options {b.options.length}, supported {admitted K [Z,W] b}"
  return false


def runVariable (m : Tables) (u v f : Nat → Nat) (nz : Nat) (M : Mat)
    (B : List Choice) : IO Bool := do
  let nw := 59 - firstW m nz
  unless firstW m nz+nw==59 && 10 ≤ nz && nz ≤ 16 && 10 ≤ nw && nw ≤ 16 do
    throw (IO.userError "bad group sizes")
  if checkVar m u v nz nw f M B then return true
  let K := base m u v nz f
  let H := internal m u v nz
  let Z := zForms K m f nz
  let W := wForms K H m f nz nw
  IO.eprintln s!"sizes {nz} {nw}, permutation {permOK f}, known {rangeOK H m nz nw}, domains {eachDomain K M}"
  trouble K M
  for b in B do
    IO.eprintln s!"options {b.options.length}, Z={Z.length}, W={W.length}, supported {admitted K [Z,W] b}"
  return false

def main (args : List String) : IO Unit := do
  if args == ["labels"] then
    for h in [:5918] do
      let m := Marked.dest h
      IO.println s!"{h} {Marked.satLabels h} {m.nx} {m.ny} {m.nt}"
    return
  unless args.isEmpty do throw (IO.userError "unexpected argument")
  let h ← IO.getStdin
  let mut sum := 0
  let mut total := 0
  repeat
    let head ← h.getLine
    if head.isEmpty then break
    let [mode,a,amount] ← ints head | throw (IO.userError "need mode, anchor, count")
    let (i,n,M,_,B) ← fromStream h
    unless n==59 do throw (IO.userError "expected order 59")
    unless amount>0 do throw (IO.userError "no placements")
    for _ in [:amount] do
      let e::q::r::t ← ints (← h.getLine) | throw (IO.userError "need placement")
      let (nz,t) ← if mode == 5 || mode == 6 then do
          let nz::rest := t | throw (IO.userError "expected Z size")
          pure (nz,rest)
        else pure (14,t)
      unless t.length=59 do throw (IO.userError "expected 59 labels")
      let lab := t.toArray
      let f := fun x => lab[x]?.getD 59
      let ok ← match mode with
      | 4 => do
        let m := Orbit.decode e
        runFixed m (flatX m q) (flatY m r) f a M B
      | 5 => do
        let m := Orbit.decode e
        unless nz ≤ 14 do throw (IO.userError "five must have low Z")
        runVariable m (flatX m q) (flatY m r) f nz M B
      | 6 => do
        let m := Marked.dest e
        unless Marked.belongs m.nt e && Marked.satLabels e == i &&
            (m.nt==16 || nz ≤ 14) && (a==1) == decide (nz ≥ 15) do
          throw (IO.userError s!"bad target {i} {e} {a} {nz}")
        runVariable m (markedX e) (markedY e) f nz M B
      | 16 => runFixed (contactSheet e q) (contactX e) (contactY q r) f a M B
      | _ => throw (IO.userError "bad mode")
      unless ok do throw (IO.userError s!"failed {mode} input {i} anchor {a} placement {e} {q} {r}")
      sum := sum + 1
    total := total+1
  IO.println s!"PASS {total} {sum}"
