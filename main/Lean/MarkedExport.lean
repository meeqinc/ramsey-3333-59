import MarkedCheck

/-! Exact ordered destinations for the external CNF audit. -/
open Schur.Join.Marked Schur.Join Schur.Sixteen
def main : IO Unit := do
  for i in [0:5918] do
    let m := dest i
    let t := [i,satLabels i,m.nx,m.ny,m.nt,typeBit m.X,typeBit m.Y,typeBit m.T,m.root,
      m.left.length,m.right.length]
    let line := t ++ m.left ++ dx i ++ m.right ++ dy i
    IO.println (String.intercalate " " (line.map toString))
