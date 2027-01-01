import RowProgram
import TwinIndex

/-! Exact comparison stream for the row lists. The stream includes
the array width and all ordered off-diagonal entries of the chart. -/
open Schur Schur.Join Schur.Join.Rect.Slots Schur.Sixteen Schur.Fourteen
def pushWord (data : ByteArray) (a : UInt32) :=
  (((data.push a.toUInt8).push (a >>> 8).toUInt8).push (a >>> 16).toUInt8).push (a >>> 24).toUInt8

def emitRows (h : IO.FS.Stream) (y : Nat) : IO Unit := do
  unless y<655 do throw (IO.userError "bad chart")
  let m := if y<651 then 14 else if y<653 then 15 else 16
  let u := if y<651 then named y else if y=651 || y=653 then U else T
  let mut buf := pushWord (pushWord ByteArray.empty y.toUInt32) m.toUInt32
  for i in [:m] do
    for j in [:m] do
      if i != j then buf := buf.push (yInk u i j).toUInt8
  for k in [5,4] do
    let l := rowList m u k
    buf := pushWord buf l.length.toUInt32
    for p in l do
      unless p.size=m do throw (IO.userError "bad row length")
      let mut a : UInt32 := 0
      for x in p do
        unless x<4 do throw (IO.userError "bad symbol")
        a := a*4+x.toUInt32
      buf := pushWord buf a
  h.write buf
  h.flush

def main (args : List String) : IO Unit := do
  let h ← IO.getStdout
  let items := if args.isEmpty then Twin.columns ++ [651,652,653,654]
    else args.map fun a => a.toNat?.getD 655
  h.write (pushWord ByteArray.empty items.length.toUInt32)
  for y in items do emitRows h y
