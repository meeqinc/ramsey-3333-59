import PentCodes

/-! All unprojected entries, including duplicates, from the charts used
in Pentagon.necessary. Each chart is preceded by its off-diagonal colours. -/
open Schur Schur.Join.Rect.Pentagon Schur.Sixteen Schur.Fourteen

@[inline] def out32 (b : ByteArray) (a : UInt32) :=
  (((b.push a.toUInt8).push (a >>> 8).toUInt8).push (a >>> 16).toUInt8).push (a >>> 24).toUInt8

def emitPent (h : IO.FS.Stream) (y : Nat) : IO Unit := do
  let t := named y
  let rings := circles t
  let mut b := out32 (out32 ByteArray.empty y.toUInt32) rings.length.toUInt32
  for a in [:14] do
    for c in [:14] do
      if a != c then b := b.push (paint t a c).toUInt8
  for s in rings do
    unless s.length=5 && trim 31 s == s do throw (IO.userError "bad pentagon")
    for a in s do b := b.push a.toUInt8
    for k in [1:4] do
      let l := choices t k 31 s
      unless l.length=(if k=1 then 9 else if k=2 then 72 else 504) do
        throw (IO.userError "bad extension count")
      for z in l do
        unless z<2^32 do throw (IO.userError "ticket overflow")
        b := out32 b z.toUInt32
  h.write b
  h.flush

def main (args : List String) : IO Unit := do
  let h ← IO.getStdout
  let n := args.head?.bind String.toNat? |>.getD 651
  unless 0<n && n≤651 do throw (IO.userError "bad chart count")
  h.write (out32 ByteArray.empty n.toUInt32)
  for i in [:n] do emitPent h i
