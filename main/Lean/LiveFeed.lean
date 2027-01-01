import LiveCompile
import SourceParse

/-! The untrusted I/O layer reads a binary LRAT stream in chunks. It
only supplies actions to Schur.Live.batch. The CNF always comes from the
specified graph input. Use mode 0 with an appended zero choice count. -/
open Schur Schur.Live Schur.Encoding

structure PartialLine where
  stage : Nat := 0
  value : Nat := 0
  shift : Nat := 0
  id : Nat := 0
  literals : Row := #[]
  refs : Row := #[]
  total : Nat := 0

def feed (s : PartialLine) (data : ByteArray) : Except String (PartialLine × Array Action) := do
  let mut stage := s.stage
  let mut value := s.value
  let mut shift := s.shift
  let mut id := s.id
  let mut literals := s.literals
  let mut refs := s.refs
  let mut total := s.total
  let mut actions := #[]
  for i in [:data.size] do
    let b := data[i]!.toNat
    if stage == 0 then
      if b == 97 then stage := 1
      else if b == 100 then stage := 4
      else throw "bad command"
      continue
    if shift > 28 || (shift == 28 && b >= 16) then throw "varint overflow"
    value := value + ((b % 128) <<< shift)
    if b >= 128 then
      shift := shift + 7
      continue
    let x := value
    value := 0
    shift := 0
    if x == 1 then throw "invalid literal"
    if stage == 1 then
      if x == 0 || x%2 != 0 then throw "invalid id"
      id := x/2
      stage := 2
    else if stage == 2 then
      if x == 0 then stage := 3
      else literals := literals.push x
    else if x != 0 then
      if x%2 != 0 then throw "negative hint unsupported"
      refs := refs.push (x/2)
    else
      if stage == 3 then
        actions := actions.push (.add id literals refs)
        total := total+1
        literals := #[]
      else actions := actions.push (.del refs)
      refs := #[]
      stage := 0
  return (⟨stage,value,shift,id,literals,refs,total⟩, actions)

def checkStream (F : Std.Sat.CNF Nat) : IO (Nat × Nat) := do
  let cin ← IO.getStdin
  let mut machine := start F
  let mut part : PartialLine := {}
  let mut bytes := 0
  repeat
    let data ← cin.read 262144
    if data.isEmpty then break
    bytes := bytes+data.size
    let .ok (next,acts) := feed part data | throw (IO.userError s!"malformed trace near byte {bytes}")
    part := next
    machine := batch machine acts
    if let .rejected := machine then
      throw (IO.userError s!"failed near byte {bytes}, id {part.id}, additions {part.total}")
  unless part.stage == 0 && success machine do
    throw (IO.userError s!"no complete refutation in {bytes} bytes")
  return (bytes,part.total)
