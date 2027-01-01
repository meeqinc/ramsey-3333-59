import LayerSizes

/-! Four cardinalities suffice to count the pairs for the overloaded
centre. The tests of minimality are needed only on the four bands
which can occur. -/
namespace Schur.Join.Layer
open Sixteen

def group (a n : Nat) :=
  ((words a 15).filter fun w => w.size == n && minimal a w).map fun w => (a,w)
def band (n : Nat) := group U n ++ group T n

theorem inBand {a n : Nat} {w : Tags} (ha : a=U ∨ a=T) (h : w ∈ catalogue a)
    (e : w.size=n) : (a,w) ∈ band n := by
  obtain ⟨m,u⟩ := List.mem_filter.mp h
  have here : (a,w) ∈ group a n :=
    List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨m,by simp [e,u]⟩,rfl⟩
  apply List.mem_append.mpr
  rcases ha with rfl|rfl
  · exact Or.inl here
  exact Or.inr here

set_option maxRecDepth 64000
set_option maxHeartbeats 120000000
theorem Ucount : (group U 5).length = 138 ∧ (group U 6).length = 54 ∧
    (group U 7).length = 10 ∧ (group U 8).length = 1 := by decide +kernel
theorem Tcount : (group T 5).length = 608 ∧ (group T 6).length = 202 ∧
    (group T 7).length = 28 ∧ (group T 8).length = 3 := by decide +kernel

theorem amounts : (band 5).length = 746 ∧ (band 6).length = 256 ∧
    (band 7).length = 38 ∧ (band 8).length = 4 := by
  obtain ⟨a,b,c,d⟩ := Ucount
  obtain ⟨e,f,g,h⟩ := Tcount
  simp only [band,List.length_append,a,b,c,d,e,f,g,h]
  decide

end Schur.Join.Layer
