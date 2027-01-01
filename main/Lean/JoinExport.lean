import JoinFinal

/-! Print the exact lists used by the two finite premises. This
executable is for a cross-check with the external generators only. -/
open Schur.Join Schur.Join.Orbit
def main : IO Unit := do
  for b in [5,4] do
    for (e,a,d) in finalCases b do
      let m := decode e
      let X := leftOrd m
      let Y := rightOrd m
      let h := [b,e,a,d,typeBit m.X,typeBit m.Y,typeBit m.T,m.root,X.length,Y.length]
      let fields := h ++ X ++ xword m a ++ Y ++ yword m d
      IO.println (String.intercalate " " (fields.map toString))
