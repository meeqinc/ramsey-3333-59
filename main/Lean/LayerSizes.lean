import LayerList

/-! Check the maximal marking on either side, including placements
with fewer than five marks. This only uses the two displayed charts. -/
namespace Schur.Join.Layer
open Sixteen
variable {a : Nat} {w : Tags}

def atMostEight (a : Nat) := (words a 15).all fun u => decide (u.size ≤ 8)

set_option maxRecDepth 65536
set_option maxHeartbeats 64000000
theorem capU : atMostEight U := by decide +kernel
theorem capT : atMostEight T := by decide +kernel

theorem bound (ha : a=U ∨ a=T) (member : w ∈ catalogue a) : w.size ≤ 8 := by
  have h : atMostEight a := ha.elim (fun e => e.symm ▸ capU) (fun e => e.symm ▸ capT)
  exact of_decide_eq_true (List.all_eq_true.mp h w (List.mem_filter.mp member).1)

theorem sizes {b : Nat} {z : Tags} (p : belongs a w b z) :
    5 ≤ w.size ∧ w.size ≤ 8 ∧ 5 ≤ z.size ∧ z.size ≤ 8 := by
  obtain ⟨ha,x,hb,y,long,_⟩ := p
  have := bound ha x
  have := bound hb y
  omega

end Schur.Join.Layer
