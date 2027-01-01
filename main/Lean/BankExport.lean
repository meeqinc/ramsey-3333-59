import RowBanks
import TwinIndex

/-! For every selected word and colour 1,2,3 export the entire set of
compatible selected words, in the order of Slots.rowList. All unused bits
of the last 32-bit entry must vanish. -/
open Schur Schur.Join Schur.Join.Rect.Slots Schur.Sixteen Schur.Fourteen

@[inline] def word32 (b : ByteArray) (a : UInt32) :=
  (((b.push a.toUInt8).push (a >>> 8).toUInt8).push (a >>> 16).toUInt8).push (a >>> 24).toUInt8

def emitPairs (h : IO.FS.Stream) (y : Nat) (inclShort : Bool) : IO Unit := do
  unless y<655 do throw (IO.userError "bad chart")
  let m := if y<651 then 14 else if y<653 then 15 else 16
  let u := if y<651 then named y else if y=651 || y=653 then U else T
  let rows := rowList m u 5 ++ (if inclShort then rowList m u 4 else [])
  let n := rows.length
  unless n>0 && n<60000 do throw (IO.userError "bad row count")
  let idx := registry rows m u
  let words := (n+31)/32
  let all := 2^n-1
  let mut pref := word32 (word32 ByteArray.empty y.toUInt32) n.toUInt32
  for p in rows do
    unless p.size=m do throw (IO.userError "bad row length")
    let mut a : UInt32 := 0
    for x in p do
      unless x<4 do throw (IO.userError "bad symbol")
      a := a*4+x.toUInt32
    pref := word32 pref a
  h.write pref
  let mut buf := ByteArray.emptyWithCapacity (12*words*n)
  for p in rows do
    for c in [1:4] do
      let mut x := partners idx (letter p) c all
      for _ in [:words] do
        buf := word32 buf x.toUInt32
        x := x >>> 32
      unless x=0 do throw (IO.userError "mask overflow")
  h.write buf
  h.flush

def main (args : List String) : IO Unit := do
  let h ← IO.getStdout
  let full := args.head? == some "--all"
  let args := if full then args.drop 1 else args
  if full && args.isEmpty then throw (IO.userError "supply chart indices with --all")
  let items := if args.isEmpty then Twin.columns ++ [651,652,653,654]
    else args.map fun a => a.toNat?.getD 655
  h.write (word32 ByteArray.empty items.length.toUInt32)
  for y in items do emitPairs h y full
