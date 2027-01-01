import MixedPatches

/-! Read-only banks can be shared by all projection queries. -/
namespace Schur.Join.Rect.Patch
open Sixteen Fourteen Board Slots Pentagon Half Reorder
variable {F C : Edges} {n t u c a b z : Nat} {D : List Nat}

def upper := [U,T].map (prepare 16)
def lowerBanks := (List.range 651).map fun i => prepare 14 (named i)

def highCheck (C : Edges) (L : List Nat) (z : Nat) :=
  upper.any fun D => run 16 D C L (fun x => if x=z then 1 else bits (List.range 16))

def lowCheck (C : Edges) (L : List Nat) :=
  lowerBanks.any fun D => run 14 D C L (fun _ => bits (List.range 14))

theorem highEq (C : Edges) (L : List Nat) (z : Nat) :
    highCheck C L z = root C L z := by
  unfold highCheck root upper
  rw [List.any_map];rfl

theorem lowEq (C : Edges) (L : List Nat) :
    lowCheck C L = small C L := by
  unfold lowCheck small lowerBanks test
  rw [List.any_map];rfl

theorem high_ok (p : Half.RootFit F D c z) (nd : D.Nodup) (m : Observed C F D c) :
    highCheck C D z = true := by
  rw [highEq]
  exact pinned p nd m

theorem low_ok {v : Nat} (p : Medium F n v c) (nd : D.Nodup)
    (h : D ⊆ nbr F (List.range n) v c) (b : D.length≤14) (m : Observed C F D c) :
    lowCheck C D = true := by
  rw [lowEq]
  obtain ⟨i,hi,l⟩ := p D nd h b
  exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,relaxed l nd m⟩

end Schur.Join.Rect.Patch
