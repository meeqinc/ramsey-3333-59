import MixedTickets

/-! Partial counts and embeddings used by the tests on a 15-row
chart. The numbering of the observed neighbours is arbitrary. -/
namespace Schur.Join.Rect.Half
open Sixteen Fourteen Board Slots Reorder
variable {F : Edges} {t u n a b j c m x : Nat} {A B D : List Nat}

theorem twoMissing (d : Encoding.OK m F) (nd : D.Nodup) (sub : D ⊆ List.range m)
    (missing : ∀ i∈D, ∀ k∈D, i≠k → F i k ≠ 0 ∧ F i k ≠ 1) : D.length ≤ 5 := by
  suffices h : Good F D [2,3] from (show Bound 2 5 from step (step zero)) h rfl
  refine ⟨nd,by decide,fun _ h _ k => d.symm _ (sub h) _ (sub k),?_,
    fun _ h _ k _ s => d.triangle _ (sub h) _ (sub k) _ (sub s)⟩
  intro i hi k hk e
  have v := List.mem_range.mp (d.uses _ (sub hi) _ (sub hk) e)
  have := missing i hi k hk e
  simp;omega

theorem columnLimit (p : Grid F n t u) (hb : b<n)
    (nd : D.Nodup) (small : ∀ a ∈ D, a<15)
    (eq : ∀ a∈D, F (row a) (col 15 b)=1) : D.length ≤ 5 := by
  have r := p.chart.good
  rw [← List.length_map (f:=row)]
  have s (i) (hi : i∈D) := List.mem_range.mpr (rowLt (small i hi) n)
  refine twoMissing r (nd.map row (fun _ _ => different)) ?_ ?_
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact s i hi
  intro x hx y hy e
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
  have k := List.mem_range.mpr (colLt hb 15)
  have a := (r.symm _ k _ (s i hi)).trans (eq i hi)
  have l := (r.symm _ k _ (s j hj)).trans (eq j hj)
  have q := r.triangle _ k _ (s i hi) _ (s j hj)
    (Ne.symm (outsideRow (small i hi) _)) (Ne.symm (outsideRow (small j hj) _)) e
    (a.trans l.symm)
  have ne : i≠j := fun h => e (congrArg row h)
  refine ⟨?_,by rwa [a] at q⟩
  rw [p.chart.rows _ _ (small _ hi) (small _ hj) ne]
  simp [skip]

theorem partialFive (d : Encoding.OK m F) (hx : x<m)
    (s : D ⊆ nbr F (List.range m) x 1) (nd : D.Nodup)
    (hj : j∈D) (hc : c ∈ (List.range 4).erase 1) :
    deg F D c j ≤ 5 := by
  have h := Mixed.subset (d.neighbors (List.mem_range.mpr hx) 1) nd s
  rw [degree_list h _ _ hj]
  exact (show Bound 2 5 from step (step zero)) (h.neighbors hj c)
    (by rw [List.length_erase_of_mem hc];rfl)

def RootFit (F : Edges) (D : List Nat) (c z : Nat) :=
  ∃ t ∈ [U,T], ∃ f : Nat → Nat, f z=0 ∧
    (∀ x∈D, f x<16) ∧ (∀ x∈D, ∀ y∈D, x≠y → f x≠f y) ∧
    ∀ x∈D, ∀ y∈D, x≠y → F x y=skip c (paint t (f x) (f y))

theorem rooted (q : Big F m x c) (s : D ⊆ nbr F (List.range m) x c) (z) (hz : z∈D) :
    RootFit F D c z := by
  obtain ⟨v,h,f,b,l,e⟩ := q
  have a := Profile.verify h
  simp only [Profile.check,Bool.and_eq_true] at a
  obtain ⟨w,k,u⟩ := List.any_eq_true.mp (List.all_eq_true.mp a.1.2 (f z)
    (List.mem_range.mpr (b _ (s hz))))
  have p := Contact.test_ok (List.all_eq_true.mp a.1.1.1 _ k)
  refine ⟨v,by simp [h],slot w ∘ f,eq_of_beq u,fun _ d => p.points.lt _ (b _ (s d)),
    fun _ d _ j ne => p.points.ne _ _ (b _ (s d)) (b _ (s j)) (l _ (s d) _ (s j) ne),?_⟩
  intro i hi j hj ne
  exact (e _ (s hi) _ (s hj) ne).trans (congrArg (skip c)
    (p.colours _ _ (b _ (s hi)) (b _ (s hj)) (l _ (s hi) _ (s hj) ne)).symm)

theorem rowProject (p : Grid F n t u) (ha : a<15)
    (s : D ⊆ nbr F (List.range (size 15 n)) (row a) 1) (nd : D.Nodup)
    (size : acrossRow F 15 n a 0=4 ∨ 15 ≤ D.length) (z) (hz : z ∈ D) :
    RootFit F D 1 z := by
  obtain ⟨_,_,short,_,more⟩ := p.lines a ha
  refine rooted (x:=row a) (m:=Rect.size 15 n) ?_ s z hz
  rcases size with u|l
  · exact short u
  apply more
  rw [degree_list p.chart.good _ _ (List.mem_range.mpr (rowLt ha n))]
  exact Nat.le_trans l (nd.length_le_of_subset s)

end Schur.Join.Rect.Half
