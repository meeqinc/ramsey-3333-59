import ContactAtlas

/-! Executable cross-check, independent of the theorems used to
justify the catalogue inside the kernel. -/
open Schur.Join.Contact Schur.Sixteen Schur.Fourteen
def line (tag : String) (xs : List Nat) : IO Unit :=
  IO.println (tag ++ " " ++ String.intercalate " " (xs.map toString))
def main : IO Unit := do
  line "L" L
  line "D" D
  for e in indices do
    line "F" ([e,fx e,ft e] ++ origin e)
  for y in [0:651] do
    line "Y" [y,named y]
  for (e,y,a) in placements do
    line "P" ([e,y,a] ++ word y a)
