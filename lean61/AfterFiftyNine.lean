import WideOne
import Deficit

/-! One more unit in the Schur consequence of a 59-vertex exclusion.
If the number of colours is even, and the previous upper bound on
the number of vertices is odd, the equality case of step fails. -/
namespace Schur

theorem stepParity {k M : Nat} (h : Bound k M)
    (even : (k+1) % 2 = 0) (odd : M % 2 = 1) :
    Bound (k+1) ((k+1)*M) := by
  intro E X P g size
  have cap := step h g size
  apply Classical.byContradiction
  intro large
  have eq : X.length = 1 + (k+1)*M := by omega
  obtain ⟨i,ip⟩ := List.length_pos_iff_exists_mem.mp (show 0 < P.length by omega)
  have reg (x) (hx : x ∈ X) : deg E X i x = M := by
    have upper (j) (jp : j ∈ P) : deg E X j x ≤ M := by
      rw [degree_list g j x hx]
      exact h (g.neighbors hx j) (by rw [List.length_erase_of_mem jp,size]; omega)
    have a := upper i ip
    have b : total (P.erase i) (fun j => deg E X j x) ≤ total (P.erase i) (fun _ => M) :=
      total_le fun j jp => upper j (List.mem_of_mem_erase jp)
    rw [total_const, List.length_erase_of_mem ip, size, Nat.add_sub_cancel] at b
    have c := sum_degrees g x hx
    rw [total_erase ip,eq,Nat.succ_mul] at c
    omega
  obtain ⟨m,em⟩ := Reach.regular_even g (List.Subset.refl X) reg
  have t : X.length % 2 = 1 := by
    rw [eq,Nat.add_mod,Nat.mul_mod,even]
    simp
  have a : (X.length * M) % 2 = 1 := by rw [Nat.mul_mod,t,odd]
  rw [em] at a
  omega

theorem sixAfter59 (h : Bound 4 58) : Bound 6 1746 :=
  stepParity (step h) (by decide) (by decide)

theorem sevenAfter59 (h : Bound 4 58) : Bound 7 12223 :=
  step (sixAfter59 h)

theorem schurAfter59 (h : Bound 4 58) {c : Nat → Nat} {N : Nat}
    (ok : Valid c 7 N) : N ≤ 12222 := by
  have u := sevenAfter59 h (toGraph ok) (by simp)
  rw [List.length_range] at u
  omega

theorem schurFromWideOne (side : OneSideForbidden)
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.TwoGaps)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromWideOne side m15 m16 nm p x five four one two large weighted) ok

end Schur
