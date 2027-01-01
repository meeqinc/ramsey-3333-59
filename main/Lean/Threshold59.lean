import Threshold

/-! A uniform alternative if no edge crosses the 14/15 threshold.
It also applies to 59 without the stronger unmarked assumption. -/
namespace Schur
namespace F59
variable (G : F59)
def AllSolo : Prop := ∃ i ∈ G.P, ∀ v ∈ G.V, G.Solo v i
def Crossing : Prop := ∃ i ∈ G.P, ∃ s ∈ G.V, G.Meets s i ∧
  ∃ r ∈ G.N s i, G.d r i ≤ 14

theorem findHigh {v} (vv : v ∈ G.V) : ∃ i ∈ G.P, G.Meets v i := by
  apply Classical.byContradiction
  intro bad
  have up : ∀ i ∈ G.P, G.d v i ≤ 14 := by
    intro i ip
    have : ¬15 ≤ G.d v i := fun d => bad ⟨i,ip,d⟩
    omega
  have q := total_le (f:=G.d v) (g:=fun _ => 14) up
  rw [total_const,G.p] at q
  have := G.sum vv
  omega

theorem oneHigh {v i} (vv : v ∈ G.V) (ip : i ∈ G.P)
    (only : ∀ j ∈ G.P, j ≠ i → ¬ G.Meets v j) : G.Solo v i := by
  have lo : ∀ j ∈ G.P.erase i, G.d v j ≤ 14 := by
    intro j jp
    have ne : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jp)
    have neg := only j (List.mem_of_mem_erase jp) ne
    unfold Meets at neg
    omega
  have t := G.sum vv
  rw [total_erase ip] at t
  have a := total_le (f:=G.d v) (g:=fun _ => 14) lo
  rw [total_const,List.length_erase_of_mem ip,G.p] at a
  have cap := G.cap vv ip
  refine ⟨by omega,?_⟩
  intro j jp ne
  have m := (List.mem_erase_of_ne ne).mpr jp
  have b := total_le (L:=(G.P.erase i).erase j) (f:=G.d v) (g:=fun _ => 14)
    (fun k hk => lo k (List.mem_of_mem_erase hk))
  rw [total_const,List.length_erase_of_mem m,List.length_erase_of_mem ip,G.p] at b
  rw [total_erase m] at t
  have := lo j m
  omega

theorem cut59 (pair : HighPairForbidden) : G.Crossing ∨ G.AllSolo := by
  by_cases yes : G.Crossing
  · exact Or.inl yes
  have closed : ∀ i ∈ G.P, ClosedHigh G.E G.V i := by
    intro i ip s sv hs r hr
    apply Classical.byContradiction
    intro lo
    exact yes ⟨i,ip,s,sv,hs,r,hr,show deg G.E G.V i r ≤ 14 by omega⟩
  have big : 51 ≤ G.V.length := by rw [G.n]; decide
  obtain ⟨v,vv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < G.V.length by rw [G.n]; decide)
  obtain ⟨i,ip,hi⟩ := G.findHigh vv
  refine Or.inr ⟨i,ip,?_⟩
  intro x xv
  apply G.oneHigh xv ip
  intro j jp ne hj
  have parity := commonEven pair G.good G.p ip jp (Ne.symm ne)
    (fun y yv => ⟨closedUniform G.good G.p big ip (closed i ip) vv hi y yv,
      closedUniform G.good G.p big jp (closed j jp) xv hj y yv⟩)
  rw [G.n] at parity
  contradiction
end F59

theorem fromThreshold59 (pair : HighPairForbidden)
    (cross : ∀ G : F59, ¬G.Crossing) (solo : ∀ G : F59, ¬G.AllSolo) : Bound 4 58 := by
  have bad (G : F59) : False := Or.elim (G.cut59 pair) (cross G) (solo G)
  intro E V P g hp
  exact atMost58 pair (fun G => (bad G).elim) (fun G => (bad G).elim) g hp
end Schur
