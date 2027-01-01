import MixedSpokes

/-! A short row admits an embedding of all its colour-1 neighbours
in one 16-point chart. The ordered 4- or 5-point part drawn from X
is moved to one of thirteen bases before the columns are assigned. -/
namespace Schur.Join.Rect.Half
open Sixteen Fourteen Board Slots Pentagon Profile Reorder
variable {F : Edges} {s A J : List Nat} {x t u v a n : Nat} {g : Nat → Nat}

def allBases (t : Nat) := shortBases t ++ bases t

theorem norm (high : Big F n x 1)
    (p : Four (localColors F 1) s ∨ Cycle (localColors F 1) 1 2 s) (nd : s.Nodup)
    (sub : s ⊆ nbr F (List.range n) x 1) :
    ∃ v ∈ [U,T], ∃ g, High F (nbr F (List.range n) x 1) v g ∧ s.map g ∈ allBases v := by
  let A := nbr F (List.range n) x 1
  obtain ⟨v,ht,f,b,d,c⟩ := high
  have w : View (localColors F 1) A v f := by
    refine ⟨b,d,?_⟩
    intro i hi j hj ne
    rw [localColors,c _ hi _ hj ne,skipLower]
  have q : ∃ g, View (localColors F 1) A v g ∧ s.map g ∈ allBases v := by
    rcases p with z|z
    · obtain ⟨g,h,l⟩ := fourNormal ht w z nd sub
      exact ⟨g,h,List.mem_append.mpr (.inl l)⟩
    obtain ⟨g,h,l⟩ := normalize ht w z nd sub
    exact ⟨g,h,List.mem_append.mpr (.inr l)⟩
  obtain ⟨g,h,l⟩ := q
  refine ⟨v,by simp [ht],g,⟨h.small,h.single,?_⟩,l⟩
  intro i hi j hj ne
  unfold yInk
  rw [← h.colour _ hi _ hj ne,localColors,c _ hi _ hj ne,skipLower]

theorem mapCols (p : Grid F n t u) (h : High F A v g)
    (sub : s ⊆ A) (small : ∀ i ∈ s, i<16)
    (cols : ∀ j ∈ J, j<n ∧ col 15 j ∈ A) :
    Maps u v (s.map g) J (g ∘ col 15) := by
  have eq (i) (hi : i∈J) (j) (hj : j∈J) (ne : i≠j) :
      F (col 15 i) (col 15 j)=yInk u i j := p.chart.cols i j (cols _ hi).1 (cols _ hj).1 ne
  refine ⟨fun _ e => h.small _ (cols _ e).2,?_,?_,?_,?_⟩
  · intro i hi e
    obtain ⟨a,ha,w⟩ := List.mem_map.mp e
    have l := small _ ha
    exact h.single _ (sub ha) _ (cols _ hi).2 (by unfold col;omega) w
  · intro i hi j hj ne
    exact h.single _ (cols _ hi).2 _ (cols _ hj).2 (by unfold col;omega)
  · intro i hi j hj ne
    exact (h.ink _ (cols _ hi).2 _ (cols _ hj).2 (by unfold col;omega)).symm.trans (eq _ hi _ hj ne)
  intro i hi j hj ne
  rw [← eq i hi j hj ne]
  exact List.mem_range.mp (p.chart.good.uses _ (List.mem_range.mpr (colLt (cols _ hi).1 15))
    _ (List.mem_range.mpr (colLt (cols _ hj).1 15)) (by unfold col;omega))

def ones (F : Edges) (n a : Nat) :=
  (List.range n).filter fun j => F (row a) (col 15 j) == 1

theorem onColumns (p : Grid F n t u) (ha : a<15) :
    ∀ j ∈ ones F n a, j<n ∧ col 15 j ∈ nbr F (List.range (size 15 n)) (row a) 1 := by
  intro j hj
  obtain ⟨r,d⟩ := List.mem_filter.mp hj
  have l := List.mem_range.mp r
  exact ⟨l,(nbr_mem p.chart.good).mpr
    ⟨List.mem_range.mpr (colLt l _),Ne.symm (outsideRow ha _),eq_of_beq d⟩⟩

theorem short (p : Grid F n t u) (ht : t=U ∨ t=T) (ha : a<15)
    (zero : acrossRow F 15 n a 0=4) :
    let A := nbr F (List.range (size 15 n)) (row a) 1
    let s := (chain t a).map row
    let J := ones F n a
    ∃ k ∈ [U,T], ∃ g, High F A k g ∧ s.map g ∈ allBases k ∧
      fill J (g ∘ col 15) ∈ extensions k u (s.map g) J := by
  obtain ⟨d,l,sub,cy⟩ := onRows p ht ha
  obtain ⟨k,b,g,h,z⟩ := norm ((p.lines _ ha).2.2.1 zero) cy d sub
  exact ⟨k,b,g,h,z,put (mapCols p h sub l (onColumns p ha))
    (List.Pairwise.filter _ List.nodup_range)⟩

end Schur.Join.Rect.Half
