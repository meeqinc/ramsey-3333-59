import MixedSubset

/-! The list of all additional rows outside five placed columns can
be restricted to subsets with no colour 0. The order of these rows
in the candidate table need not be the order in which they were placed. -/
namespace Schur.Join.Rect.Half
open Sixteen Fourteen Board Pentagon Slots Profile
variable {F : Edges} {n t u a b v : Nat} {C D : List Nat} {g : Nat → Nat}

def unused (S : List Nat) := (List.range 14).filter fun i => !S.contains i
def quiet (v : Nat) (D : List Nat) :=
  D.all fun i => D.all fun j => i==j || yInk v i j != 0
def sets (v : Nat) (S : List Nat) :=
  (picks (unused S)).filter (fun l => (2 ≤ l.length && l.length ≤ 5) && quiet v l)

theorem Image.cols (q : Image F v C D g) (s : Selection F t n a C D)
    (p : Grid F n t u) : fill C (g ∘ col 15) ∈ extensions v u [14,15] C := by
  refine put ⟨?_,?_,?_,?_,?_⟩ s.cnd
  · intro i hi;have h := q.small _ (colIn hi);dsimp;omega
  · intro i hi;have h := q.small _ (colIn hi);simp;omega
  · intro i hi j hj ne
    exact q.single _ (colIn hi) _ (colIn hj) (by unfold col;omega)
  · intro i hi j hj ne
    have r := List.mem_range.mp (List.mem_filter.mp (s.columns hi)).1
    have l := List.mem_range.mp (List.mem_filter.mp (s.columns hj)).1
    exact (q.edge _ (colIn hi) _ (colIn hj) (by unfold col;omega)).symm.trans
      (p.chart.cols i j r l ne)
  intro i hi j hj ne
  have r := List.mem_range.mp (List.mem_filter.mp (s.columns hi)).1
  have l := List.mem_range.mp (List.mem_filter.mp (s.columns hj)).1
  rw [show yInk u i j = F (col 15 i) (col 15 j) from (p.chart.cols i j r l ne).symm]
  exact List.mem_range.mp (p.chart.good.uses _ (List.mem_range.mpr (colLt r 15)) _
    (List.mem_range.mpr (colLt l 15)) (by unfold col;omega))

theorem Image.extra (q : Image F v C D g) (s : Selection F t n a C D)
    (p : Grid F n t u) (l : 2 ≤ D.length) (h : D.length ≤ 5) :
    ∃ L ∈ sets v (C.map (g ∘ col 15)), (D.map (g ∘ row)).Perm L := by
  let S := C.map (g ∘ col 15)
  let J := D.map (g ∘ row)
  have nd : J.Nodup := by
    unfold J List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun {_ _} hx hy ne =>
      q.single _ (rowIn hx) _ (rowIn hy) (different ne)) s.rnd
  have sub : J ⊆ unused S := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (q.small _ (rowIn hj)),?_⟩
    rw [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
    intro t
    obtain ⟨k,hk,e⟩ := List.mem_map.mp t
    exact q.single _ (colIn hk) _ (rowIn hj) (Ne.symm (outsideRow (s.rowEdge _ hj).1 k)) e
  let L := (unused S).filter J.contains
  have ld : L.Nodup := List.Pairwise.filter _ (List.Pairwise.filter _ List.nodup_range)
  have perm : J.Perm L := by
    apply (List.perm_ext_iff_of_nodup nd ld).mpr
    intro i
    simpa [L] using (show i∈J ↔ i ∈ unused S ∧ i∈J from
      ⟨fun e => ⟨sub e,e⟩,And.right⟩)
  have eq : D.length = L.length := by simpa [J] using perm.length_eq
  refine ⟨L,List.mem_filter.mpr ⟨picked _ _,Bool.and_eq_true_iff.mpr ⟨by simp [←eq,l,h],?_⟩⟩,perm⟩
  unfold quiet
  refine List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr (fun j hj => ?_))
  by_cases e : i=j
  · simp [e]
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hi)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (perm.mem_iff.mpr hj)
  have ne : x≠y := fun w => e (congrArg (g ∘ row) w)
  have d := (p.chart.rows _ _ (s.rowEdge _ hx).1 (s.rowEdge _ hy).1 ne).symm.trans
    (q.edge _ (rowIn hx) _ (rowIn hy) (different ne))
  rw [Bool.or_eq_true]
  right
  apply bne_iff_ne.mpr
  change yInk v (g (row x)) (g (row y)) ≠ 0
  rw [← d]
  simp [skip]

end Schur.Join.Rect.Half
