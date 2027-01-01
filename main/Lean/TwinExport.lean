import MixedTables

/-! Executable comparison of the ordered lists with the rectangle inputs.
No generated file or runtime decision is used to prove a theorem. -/
open Schur Schur.Join Schur.Sixteen Schur.Fourteen
def main : IO Unit := do
  for (x,y) in Mixed.pairs do
    IO.println s!"M {x} {y}"
  for (y,x) in Twin.rectangles do
    IO.println s!"R {y} {named y} {x}"
