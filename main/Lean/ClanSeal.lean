import ClanThick

/-! A closed set for colour l.  A monochromatic i-neighbourhood
can have at most two points outside a component that it meets. -/
namespace Schur.Clan
open DoubleHit Dense TwoAcross Reach
variable {E : Edges} {A B D : List Nat} {x y i j l : Nat}

def Sealed (E : Edges) (A B : List Nat) (l : Nat) : Prop :=
  ∀ v ∈ B, ∀ w ∈ A, v ≠ w → E v w = l → w ∈ B

theorem closedBy (nd : A.Nodup) (nb : B.Nodup) (sub : B ⊆ A)
    (eq : ∀ v ∈ B, deg E A l v ≤ deg E B l v) : Sealed E A B l := by
  intro v hv w hw ne e
  apply Classical.byContradiction
  intro out
  have r := restDeg (E:=E) nd nb sub l v
  have b : 0 < deg E (rest A B) l v := by
    rw [← hit_len]
    exact List.length_pos_iff_exists_mem.mpr ⟨w,mem_hit.mpr ⟨inRest.mpr ⟨hw,out⟩,ne,e⟩⟩
  have := eq v hv
  omega

namespace Thick
variable (h : Thick E A i j l)
include h

theorem opposite (s : Sealed E A B l) : Sealed E A (rest A B) l := by
  intro v hv w hw ne e
  obtain ⟨ha,hb⟩ := inRest.mp hv
  exact inRest.mpr ⟨hw,fun wb => hb (s w wb v ha (Ne.symm ne)
    ((h.g.symm w hw v ha).trans e))⟩

theorem fewBeyond (hx : x ∈ A) (s : Sealed E A B l) (sub : B ⊆ A)
    (touch : 0 < deg E B i x) : deg E A i x ≤ deg E B i x + 2 := by
  obtain ⟨y,yb,ne,e⟩ := deg_pos touch
  let T := hit E i x A
  have g : Good E T [j,l] := h.circle hx
  have yt : y ∈ T := mem_hit.mpr ⟨sub yb,ne,e⟩
  have a := Reach.lower g yt (show l ∈ [j,l] by simp) (m:=1) rfl
    (show Bound 1 2 from step zero)
  have out : y ∉ hit E l y T := by simp
  have sz : (y :: hit E l y T).length ≤ (hit E i x B).length := by
    apply card_subset (List.nodup_cons.mpr ⟨out,List.filter_sublist.nodup g.vertices⟩)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|v
    · exact mem_hit.mpr ⟨yb,ne,e⟩
    obtain ⟨zt,d,col⟩ := mem_hit.mp v
    obtain ⟨za,p,q⟩ := mem_hit.mp zt
    exact mem_hit.mpr ⟨s y yb z za d col,p,q⟩
  have length : T.length = deg E A i x := hit_len
  rw [List.length_cons,hit_len,hit_len] at sz
  omega

theorem separated (hx : x ∈ A) (nb : B.Nodup) (sub : B ⊆ A) (s : Sealed E A B l)
    (touch : 0 < deg E B i x) (few : deg E B i x ≤ 3) : deg E A i x ≤ 4 := by
  have e := restDeg (E:=E) h.g.vertices nb sub i x
  by_cases d : 0 < deg E (rest A B) i x
  · have := h.fewBeyond hx s sub touch
    have := h.fewBeyond hx (h.opposite s) List.filter_sublist.subset d
    omega
  omega

theorem noFourEleven (n : A.length = 11) (nb : B.Nodup) (sub : B ⊆ A)
    (cl : Clean E B i) (len : B.length = 4) (one : ∀ x ∈ B, deg E B j x = 1) : False := by
  have s : Sealed E A B l := by
    apply closedBy h.g.vertices nb sub
    intro v hv
    have := h.internal nb sub hv
    have := h.third (sub hv)
    have := cleanZero cl hv
    have := one v hv
    omega
  obtain ⟨v,hv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < B.length by omega)
  have jv := one v hv
  have := h.swap.fewBeyond (sub hv) s sub (by omega)
  have := h.swap.eleven n (sub hv)
  omega

theorem tightTwelve (n : A.length = 12) :
    total A (fun x => deg E A i x + deg E A j x) ≤ 110 := by
  let f := fun x => deg E A i x + deg E A j x
  by_cases z : ∃ x ∈ A, 10 ≤ f x
  · obtain ⟨x,hx,b⟩ := z
    have eq : deg E A i x = 5 ∧ deg E A j x = 5 := by
      have := h.five hx
      have := h.swap.five hx
      unfold f at b
      omega
    let R := hit E i x A ++ hit E j x A
    have nr : R.Nodup := by
      refine List.nodup_append.mpr ⟨List.filter_sublist.nodup h.g.vertices,
        List.filter_sublist.nodup h.g.vertices,?_⟩
      intro u hu v hv e
      subst v
      exact h.ne.1.1 ((mem_hit.mp hu).2.2.symm.trans (mem_hit.mp hv).2.2)
    have sr : R ⊆ A := by
      intro v hv
      rcases List.mem_append.mp hv with a|a <;> exact (mem_hit.mp a).1
    have mr : R.length = 10 := by simp [R,hit_len,eq.1,eq.2]
    have low : total R f ≤ R.length * 9 := by
      apply bounded
      intro y hy
      have t : 2 ≤ deg E A l y := by
        rcases List.mem_append.mp hy with a|a
        · exact h.fiveAdjacent hx eq.1 a
        exact h.swap.fiveAdjacent hx eq.2 a
      have := h.sum (sr hy)
      unfold f
      omega
    have high : total (rest A R) f ≤ (rest A R).length * 10 := by
      apply bounded
      intro y hy
      have := h.five (inRest.mp hy).1
      have := h.swap.five (inRest.mp hy).1
      unfold f
      omega
    have := restLen h.g.vertices nr sr
    rw [← pieces h.g.vertices nr sr]
    change total R f + total (rest A R) f ≤ 110
    omega
  have t : total A f ≤ A.length * 9 :=
    bounded (fun x hx => Nat.le_of_not_gt (fun a => z ⟨x,hx,a⟩))
  change total A f ≤ 110
  omega

end Thick
end Schur.Clan
