import SourceParse
import LiveCompile

/-! Produce the exact ordered literal stream of the certified formula.
Each literal is 2*(atom+1) plus the negation bit. Zero ends a clause. -/
open Schur Schur.Encoding Schur.Encoding.Augmented Std.Sat

def wordLE (data : ByteArray) (a : UInt32) :=
  (((data.push a.toUInt8).push (a >>> 8).toUInt8).push (a >>> 16).toUInt8).push (a >>> 24).toUInt8

def dump (h : IO.FS.Stream) (cnf : CNF Nat) : IO Unit := do
  let mut data := ByteArray.emptyWithCapacity (cnf.clauses.size*16)
  for c in cnf.clauses do
    for (v,positive) in c.literals do
      unless v+1 < 65536 do throw (IO.userError "variable out of range")
      let code := 2*(v+1)+(if positive then 0 else 1)
      data := wordLE data code.toUInt32
    data := wordLE data 0
  unless data.size < 2^32 do throw (IO.userError "message too long")
  h.write (wordLE ByteArray.empty data.size.toUInt32)
  h.write data
  h.flush

def main : IO Unit := do
  let h ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let head ← h.getLine
    if head.isEmpty then break
    let [mode] ← ints head | throw (IO.userError "bad mode")
    let (_,n,_,N,B) ← fromStream h
    let some F := Live.build n (domains N) B mode |
      throw (IO.userError "encoding or selector check failed")
    dump out F
