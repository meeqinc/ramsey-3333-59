import DenseBatch

open Schur Schur.Sixteen Schur.Fourteen Schur.Join Schur.Join.Rect.Profile Schur.Join.Rect.Slots

@[inline] def add32 (b : ByteArray) (a : UInt32) :=
  (((b.push a.toUInt8).push (a >>> 8).toUInt8).push (a >>> 16).toUInt8).push (a >>> 24).toUInt8

def supports (u : Nat) : List Nat := Id.run do
  let mut h : Std.TreeSet Nat := ∅
  for k in [5,4] do
    for w in rowList 14 u k do
      let mut z := 0
      for i in [:14] do
        if letter w i = 1 then z := z + 2^i
      h := h.insert z
  return h.toList

def emitAll (h : IO.FS.Stream) (y : Nat) : IO Unit := do
  unless y<651 do throw (IO.userError "index too large")
  let u := named y
  let list := supports u
  let mut data := add32 (add32 ByteArray.empty y.toUInt32) list.length.toUInt32
  for w in list do
    let s := (List.range 14).filter (fun j => w.testBit j)
    let vals := emitList u s
    data := add32 (add32 data w.toUInt32) vals.length.toUInt32
    for r in vals do
      unless r.length=5 do throw (IO.userError "label array")
      for e in r do
        unless e < 2^28 do throw (IO.userError "label overflow")
        data := add32 data e.toUInt32
  h.write data
  h.flush

def main (args : List String) : IO Unit := do
  let h ← IO.getStdout
  let ys := if args.isEmpty then Twin.columns else args.map fun a => a.toNat?.getD 651
  h.write (add32 ByteArray.empty ys.length.toUInt32)
  for y in ys do emitAll h y
