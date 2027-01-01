import MixedKeys

open Schur Schur.Sixteen Schur.Join.Rect Schur.Join.Rect.Slots Schur.Join.Rect.Half

@[inline] def add32 (b : ByteArray) (a : UInt32) :=
  (((b.push a.toUInt8).push (a >>> 8).toUInt8).push (a >>> 16).toUInt8).push (a >>> 24).toUInt8

def supports (n u : Nat) : List Nat := Id.run do
  let mut h : Std.TreeSet Nat := ∅
  for w in Half.words n u do
    let mut z := 0
    for i in [:n] do
      if letter w i = 1 then z := z + 2^i
    h := h.insert z
  return h.toList

def emitChart (h : IO.FS.Stream) (n y : Nat) : IO Unit := do
  let u := if y=0 then U else T
  let list := supports n u
  h.write (add32 (add32 (add32 ByteArray.empty n.toUInt32) y.toUInt32) list.length.toUInt32)
  for w in list do
    let s := (List.range n).filter (fun j => w.testBit j)
    let mut keys : Std.HashSet Nat := ∅
    for (role,code) in cached u s do
      unless role < 3 && code < 3^s.length do throw (IO.userError "role or code out of range")
      keys := keys.insert (4*code+role)
    let mut data := add32 (add32 ByteArray.empty w.toUInt32) keys.size.toUInt32
    for k in keys do
      unless k < 2^32 do throw (IO.userError "overflow")
      data := add32 data k.toUInt32
    h.write data
  h.flush

def main (args : List String) : IO Unit := do
  let n := (args.head?.getD "0").toNat?.getD 0
  unless n = 15 || n = 16 do throw (IO.userError "expected width 15 or 16")
  let h ← IO.getStdout
  for y in [0,1] do emitChart h n y
