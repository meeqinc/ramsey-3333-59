import PatchIndex

/-! Check raw rejections recorded by patchMixed.cpp. The edge order
is (1,0), (2,0), (2,1), ... with the absent colour removed.
3 denotes an unexposed edge. In mode H the first vertex is rooted. -/
open Schur Schur.Join.Rect.Patch

def decodeLine (s : String) : IO (Bool × Nat × Array Nat) := do
  let raw := s.trimAscii.toString.toUTF8
  unless raw.size > 1 && (raw[0]! == 72 || raw[0]! == 76) do
    throw (IO.userError "expected H or L")
  let hi := raw[0]! == 72
  let mut len := 2
  while len < 16 && len*(len-1)/2 < raw.size-1 do
    len := len+1
  unless len*(len-1)/2 == raw.size-1 && (hi || len≤14) do
    throw (IO.userError "bad edge count")
  let mut a := Array.replicate (len*len) (3 : Nat)
  let mut k := 1
  for i in [:len] do
    for j in [:i] do
      let z := raw[k]!.toNat
      unless 48 ≤ z && z ≤ 51 do throw (IO.userError "bad edge")
      let c := z-48
      a := (a.set! (i*len+j) c).set! (j*len+i) c
      k := k+1
  return (hi,len,a)

def evalLine (s : String) : IO (Bool × Nat × Bool) := do
  let (hi,n,a) ← decodeLine s
  let C : Edges := fun i j => a[i*n+j]!
  let r := List.range n
  return (hi,n,if hi then highCheck C r 0 else lowCheck C r)

abbrev Code := Nat × UInt64 × UInt64

def look (n : Nat) (a : Array Nat) : Edges := fun i j => a[i*n+j]!

def against (first stop : Nat) : IO Unit := do
  unless first<stop && stop≤651 do throw (IO.userError "chart interval")
  let inp ← IO.getStdin
  let mut cases : Std.HashMap Code (List (Array Nat)) := ∅
  let mut sizes : Array Nat := Array.replicate 15 0
  let mut rows := 0
  repeat
    let s ← inp.getLine
    if s.isEmpty then break
    let (hi,n,v) ← decodeLine s
    if hi || s.contains '3' then throw (IO.userError "need a complete L record")
    let key := (n,quick (look n v) (List.range n))
    cases := cases.insert key (v :: cases.getD key [])
    sizes := sizes.modify n (·+1)
    rows := rows+1
  unless rows>0 do throw (IO.userError "no queries")
  let subs := (Schur.Join.Rect.Slots.picks (List.range 14)).filter fun t =>
    sizes[t.length]! > 0
  let mut seen : Nat := 0
  let mut agree := 0
  let mut tried := 0
  IO.println s!"queries {rows} codes {cases.size} by size {sizes} subsets {subs.length}"
  for j in [first:stop] do
    let t := Schur.Fourteen.named j
    let table := tableOf (Schur.Sixteen.paint t)
    let F := atCell table
    let bank := prepare 14 t
    for A in subs do
      let n := A.length
      let k := (n,quick F A)
      seen := seen+1
      if let some ys := cases[k]? then
        agree := agree+1
        for v in ys do
          tried := tried+1
          if run 14 bank (look n v) (List.range n)
              (fun _ => Schur.Join.Rect.Slots.bits (List.range 14)) then
            throw (IO.userError s!"survivor {j} {n} {v}")
    if (j+1-first)%50 == 0 then
      IO.println s!"through {j} subsets {seen} matches {agree} tests {tried}"
      (← IO.getStdout).flush
  IO.println s!"checked interval [{first},{stop}) subsets {seen} matches {agree} tests {tried}"

def main (args : List String) : IO Unit := do
  if let ["catalog",u,v] := args then
    return ← against (u.toNat?.getD 651) (v.toNat?.getD 0)
  if args == ["catalog"] then return ← against 0 651
  let inp ← IO.getStdin
  let mut low := 0
  let mut high := 0
  let mut freq := Array.replicate 17 (0 : Nat)
  repeat
    let s ← inp.getLine
    if s.isEmpty then break
    let (hi,n,p) ← evalLine s
    if args == ["test"] then IO.println s!"{n} {p}"
    else if p then throw (IO.userError s!"valid placement at {low+high}: {s}")
    if hi then high := high+1 else low := low+1
    freq := freq.modify n (·+1)
    if (high+low)%50000 == 0 then IO.println s!"read {high} high {low} low"
  if high+low=0 then throw (IO.userError "empty input")
  IO.println s!"checked {high} high {low} low by size {freq}"
