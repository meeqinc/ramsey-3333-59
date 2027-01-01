import DenseTags
import TwinIndex
/-! Output the five labels from each complete extension. The palettes
and the masks of the six bases are built once for all supports. -/
namespace Schur.Join.Rect.Profile
open Sixteen Slots

structure Plan where
  t : Nat
  b : List Nat
  table : PaletteTable
  start : Nat

def plans := [U,T].flatMap fun t => (bases t).map fun b => Plan.mk t b (palette t) (starts b)

def emitList (u : Nat) (j : List Nat) := plans.flatMap fun p =>
  (putAll p.table u p.start j).map (wordsAt p.t p.b)

theorem emitEq (u : Nat) (j : List Nat) : emitList u j = patterns u j := by
  simp only [emitList,plans,List.flatMap_assoc,List.flatMap_map,extensions,patterns]

end Schur.Join.Rect.Profile
