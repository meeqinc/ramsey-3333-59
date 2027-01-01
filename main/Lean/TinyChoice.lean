import SmallChoice

/-! In at most ten vertices either one vertex has at most seven neighbours
in a prescribed pair of colours and at most five in each, or there are
exactly ten vertices and every degree in either colour is four. -/
namespace Schur.Dense
open TwoAcross DoubleHit Reach Price
variable {E : Edges} {V P L Q : List Nat} {i j x y : Nat}

def Seven (E : Edges) (L : List Nat) (i j x : Nat) : Prop :=
  deg E L i x ≤ 5 ∧ deg E L j x ≤ 5 ∧ deg E L i x + deg E L j x ≤ 7

theorem Seven.choice (s : Seven E L i j x) : FourOrTwo E L i j x := by
  unfold Seven at s
  unfold FourOrTwo
  omega

theorem gapBoth (nd : Q.Nodup) (sub : Q ⊆ L) (ij : i ≠ j)
    (cl : Clean E Q i) (hx : x ∈ Q) :
    deg E L i x + deg E L j x + Q.length ≤ L.length + deg E Q j x := by
  let f := fun a => 1 - (bit E i x a + bit E j x a)
  have eq (A) : deg E A i x + deg E A j x + total A f = A.length := by
    unfold deg
    rw [← total_add,← total_add]
    have h : total A (fun a => bit E i x a + bit E j x a + f a) =
        total A (fun _ => 1) := by
      apply total_eq; intro a _
      unfold f bit
      split <;> split <;> simp_all
    simpa using h
  have z : deg E Q i x = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨u,hu,ne,e⟩ := deg_pos pos
    exact cl x hx u hu ne e
  have u := subsetSum nd sub f
  have a := eq L
  have b := eq Q
  omega

/-- A colour-i independent set on which the two-colour degree is
at least eight can have at most four members. -/
theorem eightCap (g : Good E V P) (sub : L ⊆ V) (ij : i ≠ j)
    (nd : Q.Nodup) (qs : Q ⊆ L) (cl : Clean E Q i)
    (big : ∀ x ∈ Q, 8 ≤ deg E L i x + deg E L j x) :
    Q.length + 16 ≤ 2 * L.length ∨ Q.length = 0 := by
  by_cases e : Q.length = 0
  · exact Or.inr e
  left
  have h (x) (hx : x ∈ Q) : 8 + Q.length ≤ L.length + deg E Q j x :=
    Nat.le_trans (Nat.add_le_add_right (big x hx) _) (gapBoth nd qs ij cl hx)
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < Q.length)
  have a := h x hx
  by_cases c : 0 < deg E Q j x
  · obtain ⟨y,hy,xy,f⟩ := deg_pos c
    have b := h y hy
    have m := degreeApart g (qs.trans sub) (sub (qs hx)) (sub (qs hy)) xy f
    omega
  omega

theorem capAbsent (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (n : L.length ≤ 10) (no : ¬∃ u ∈ L, Seven E L i j u) (hx : x ∈ L) :
    deg E L i x ≤ 5 := by
  apply Nat.le_of_not_gt
  intro six
  let Q := hit E i x L
  have qn : Q.Nodup := List.filter_sublist.nodup nd
  have qs : Q ⊆ L := List.filter_sublist.subset
  have q : Q.length = deg E L i x := hit_len
  have cl : Clean E Q i :=
    inStar g (sub hx) (qs.trans sub) (fun _ h => (mem_hit.mp h).2)
  have bound (u) (hu : u ∈ Q) : deg E L i u ≤ 4 := by
    have := independentGap (E:=E) nd qn qs cl hu
    omega
  have big (u) (hu : u ∈ Q) : 8 ≤ deg E L i u + deg E L j u := by
    apply Nat.le_of_not_gt
    intro small
    have h := bound u hu
    have hi : 6 ≤ deg E L j u := by
      by_cases e : deg E L j u ≤ 5
      · exact (no ⟨u,qs hu,Nat.le_trans h (by decide),e,by omega⟩).elim
      omega
    have m := gapBoth qn qs ij cl hu
    obtain ⟨w,hw,uw,e⟩ := deg_pos (by omega : 0 < deg E Q j u)
    have both (v) (hv : v ∈ Q) : deg E L j v = deg E (L.erase x) j v := by
      have a := (mem_hit.mp hv).2
      have b : E v x ≠ j := fun f => ij (a.2.symm.trans ((g.symm x (sub hx) v (sub (qs hv))).trans f))
      unfold deg
      rw [total_erase hx]
      simp [bit,b]
    have t := degreeApart g (List.Subset.trans (List.erase_subset (a:=x) (l:=L)) sub)
      (sub (qs hu)) (sub (qs hw)) uw e
    rw [← both u hu,← both w hw,List.length_erase_of_mem hx] at t
    have h' := bound w hw
    exact no ⟨w,qs hw,by omega,by omega,by omega⟩
  have := eightCap g sub ij qn qs cl big
  omega

theorem sevenOrFour (g : Good E V P) (nd : L.Nodup) (sub : L ⊆ V) (ij : i ≠ j)
    (pos : 0 < L.length) (n : L.length ≤ 10) :
    (∃ x ∈ L, Seven E L i j x) ∨
      (L.length = 10 ∧ ∀ x ∈ L, deg E L i x = 4 ∧ deg E L j x = 4) := by
  by_cases s : ∃ x ∈ L, Seven E L i j x
  · exact Or.inl s
  right
  have s' : ¬∃ x ∈ L, Seven E L j i x := by
    rintro ⟨x,hx,a,b,c⟩
    exact s ⟨x,hx,b,a,by omega⟩
  have big (x) (hx : x ∈ L) : 8 ≤ deg E L i x + deg E L j x := by
    apply Nat.le_of_not_gt
    intro h
    exact s ⟨x,hx,capAbsent g nd sub ij n s hx,capAbsent g nd sub (Ne.symm ij) n s' hx,by omega⟩
  have bound (x) (hx : x ∈ L) (c d : Nat) (cd : c ≠ d)
      (b : ∀ v ∈ L, 8 ≤ deg E L c v + deg E L d v) :
      deg E L c x + 16 ≤ 2 * L.length ∨ deg E L c x = 0 := by
    let Q := hit E c x L
    have qs : Q ⊆ L := List.filter_sublist.subset
    have cl : Clean E Q c := inStar g (sub hx) (qs.trans sub) (fun _ h => (mem_hit.mp h).2)
    rw [← hit_len]
    exact eightCap g sub cd (List.filter_sublist.nodup nd) qs cl (fun v hv => b v (qs hv))
  have pair (x) (hx : x ∈ L) : L.length = 10 ∧ deg E L i x = 4 ∧ deg E L j x = 4 := by
    have a := bound x hx i j ij big
    have b := bound x hx j i (Ne.symm ij) (fun v hv => by have := big v hv; omega)
    have := big x hx
    omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp pos
  exact ⟨(pair x hx).1,fun y hy => (pair y hy).2⟩

end Schur.Dense
