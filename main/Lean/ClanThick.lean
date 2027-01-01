import ClanTools

/-! In a three-colouring the first two colours together account for
at least eight edges at every vertex of a solo class. -/
namespace Schur.Clan
open DoubleHit Dense TwoAcross Join Reach
variable {E : Edges} {A B W : List Nat} {x y i j l : Nat}

structure Thick (E : Edges) (A : List Nat) (i j l : Nat) : Prop where
  g : Good E A [i,j,l]
  floor : ∀ x ∈ A, 8 ≤ deg E A i x + deg E A j x

namespace Thick
variable (h : Thick E A i j l)
include h

theorem ne : (i ≠ j ∧ i ≠ l) ∧ j ≠ l := by
  simpa using h.g.colors

theorem swap : Thick E A j i l := by
  have r := h.g
  refine ⟨⟨r.vertices,?_,r.symm,?_,r.triangle⟩,?_⟩
  · simp [(h.ne).2,Ne.symm h.ne.1.1,h.ne.1.2]
  · intro u hu v hv d
    simpa [or_left_comm] using r.uses u hu v hv d
  intro u hu
  rw [Nat.add_comm]
  exact h.floor u hu

theorem sum (hx : x ∈ A) :
    deg E A i x + deg E A j x + deg E A l x + 1 = A.length := by
  have e := sum_degrees h.g x hx
  simp only [total_cons,total_nil] at e
  have := List.length_pos_of_mem hx
  omega

theorem five (hx : x ∈ A) : deg E A i x ≤ 5 := by
  rw [degree_list h.g i x hx]
  exact (show Bound 2 5 from step (step zero)) (h.g.neighbors hx i) (by simp)

theorem three (hx : x ∈ A) : 3 ≤ deg E A i x := by
  have := h.swap.five hx
  have := h.floor x hx
  omega

theorem third (hx : x ∈ A) : deg E A l x + 9 ≤ A.length := by
  have := h.sum hx
  have := h.floor x hx
  omega

theorem colours (nb : B.Nodup) (sub : B ⊆ A) (cl : Clean E B i) : Good E B [j,l] :=
  noFirst h.g nb sub cl

theorem circle (hx : x ∈ A) : Good E (hit E i x A) [j,l] :=
  h.colours (List.filter_sublist.nodup h.g.vertices) List.filter_sublist.subset
    (starClean h.g hx (List.Subset.refl _) i)

theorem internal (nb : B.Nodup) (sub : B ⊆ A) (hx : x ∈ B) :
    deg E B i x + deg E B j x + deg E B l x + 1 = B.length := by
  have e := sum_degrees (Mixed.subset h.g nb sub) x hx
  simp only [total_cons,total_nil] at e
  have := List.length_pos_of_mem hx
  omega

theorem freeOf (nb : B.Nodup) (sub : B ⊆ A) (cl : Clean E B i) : B.length ≤ 5 :=
  (show Bound 2 5 from step (step zero)) (h.colours nb sub cl) rfl

theorem outsideTwo (nb : B.Nodup) (sub : B ⊆ A) (cl : Clean E B i) (xa : x ∈ A) :
    deg E B j x ≤ 2 := atMostTwo (h.colours nb sub cl) xa h.g sub

theorem aloneEleven (n : A.length = 11) (nb : B.Nodup) (sub : B ⊆ A) (cl : Clean E B i) :
    B.length ≤ 4 := by
  apply Nat.le_of_not_gt
  intro gt
  have len : B.length = 5 := Nat.le_antisymm (h.freeOf nb sub cl) gt
  have clean : ∀ z ∈ rest A B, deg E B l z = 0 := by
    intro z hz
    obtain ⟨za,zb⟩ := inRest.mp hz
    apply Nat.eq_zero_of_not_pos
    intro t
    obtain ⟨v,hv,d,e⟩ := deg_pos t
    have g := atTwo (h.colours nb sub cl) len hv
    have f := h.third (sub hv)
    have b := restDeg (E:=E) h.g.vertices nb sub l v
    have p : 0 < deg E (rest A B) l v := by
      rw [← hit_len]
      exact List.length_pos_iff_exists_mem.mpr ⟨z,mem_hit.mpr
        ⟨hz,Ne.symm d,(h.g.symm v (sub hv) z za).trans e⟩⟩
    omega
  have big (z) (hz : z ∈ rest A B) : 3 ≤ deg E B i z := by
    obtain ⟨za,zb⟩ := inRest.mp hz
    have := h.outsideTwo nb sub cl za
    have := crossed h.g sub za zb
    have := clean z hz
    omega
  have c : Clean E (rest A B) i := by
    intro u hu v hv d e
    have r := degreeApart h.g sub (inRest.mp hu).1 (inRest.mp hv).1 d e
    have := big u hu
    have := big v hv
    omega
  have := h.freeOf (B:=rest A B) (List.filter_sublist.nodup h.g.vertices)
    List.filter_sublist.subset c
  have := restLen h.g.vertices nb sub
  omega

theorem eleven (n : A.length = 11) (hx : x ∈ A) : deg E A i x = 4 := by
  have b (d e) (s : Thick E A d e l) : deg E A d x ≤ 4 := by
    rw [← hit_len]
    exact s.aloneEleven n (List.filter_sublist.nodup h.g.vertices)
      List.filter_sublist.subset (starClean h.g hx (List.Subset.refl _) d)
  have := b _ _ h
  have := b _ _ h.swap
  have := h.floor x hx
  omega

theorem fiveAdjacent (hx : x ∈ A) (e : deg E A i x = 5)
    (hy : y ∈ hit E i x A) : 2 ≤ deg E A l y := by
  have g := h.circle hx
  have b := atTwo g (hit_len.trans e) hy
  exact b ▸ restrictDeg g.vertices (show hit E i x A ⊆ A from List.filter_sublist.subset) l y

end Thick
end Schur.Clan
