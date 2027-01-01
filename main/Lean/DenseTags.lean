import DenseExtend

/-! When a row is high in colour 1, place the ordered five-cycle
from X and every column touched by that colour at once. The colour
array has two lanes of fourteen bits, low bits first. -/
namespace Schur.Join.Rect.Profile
open Sixteen Board Slots Pentagon
variable {F : Edges} {s A J : List Nat} {x t u v a : Nat}
  {g : Nat → Nat}

def mark (i c : Nat) := ((c%2) + 16384*(c/2)) * 2^i

def wordsAt (v : Nat) (b : List Nat) (p : Map) :=
  b.map fun a => (p.map fun z => mark z.1 (yInk v a z.2)).sum

def observed (F : Edges) (s J : List Nat) :=
  s.map fun i => (J.map fun j => mark j (F i (col 16 j))).sum

def patterns (u : Nat) (J : List Nat) :=
  [U,T].flatMap fun k => (bases k).flatMap fun b =>
    (extensions k u b J).map (wordsAt k b)

structure High (F : Edges) (A : List Nat) (v : Nat) (g : Nat → Nat) : Prop where
  small : ∀ i ∈ A, g i<16
  single : ∀ i ∈ A, ∀ j ∈ A, i≠j → g i≠g j
  ink : ∀ i ∈ A, ∀ j ∈ A, i≠j → F i j=yInk v (g i) (g j)

theorem moveToBasis (high : Big F 31 x 1)
    (p : Cycle (localColors F 1) 1 2 s) (nd : s.Nodup)
    (sub : s ⊆ nbr F (List.range 31) x 1) :
    ∃ v ∈ [U,T], ∃ g, High F (nbr F (List.range 31) x 1) v g ∧ s.map g ∈ bases v := by
  let A := nbr F (List.range 31) x 1
  obtain ⟨v,ht,f,b,d,c⟩ := high
  have w : View (localColors F 1) A v f := by
    refine ⟨b,d,?_⟩
    intro i hi j hj ne
    rw [localColors,c _ hi _ hj ne,skipLower]
  obtain ⟨g,h,l⟩ := normalize ht w p nd sub
  refine ⟨v,by simp [ht],g,⟨h.small,h.single,?_⟩,l⟩
  intro i hi j hj ne
  unfold yInk
  rw [← h.colour _ hi _ hj ne,localColors,c _ hi _ hj ne,skipLower]

theorem mapsOn (p : Base F 16 14 t u) (h : High F A v g)
    (sub : s ⊆ A) (small : ∀ i ∈ s, i<17)
    (cols : ∀ j ∈ J, j<14 ∧ col 16 j ∈ A) :
    Maps u v (s.map g) J (g ∘ col 16) := by
  have eq (i) (hi : i∈J) (j) (hj : j∈J) (ne : i≠j) :
      F (col 16 i) (col 16 j)=yInk u i j := p.cols i j (cols _ hi).1 (cols _ hj).1 ne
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
  exact List.mem_range.mp (p.good.uses _ (List.mem_range.mpr (colLt (cols _ hi).1 16))
    _ (List.mem_range.mpr (colLt (cols _ hj).1 16)) (by unfold col;omega))

theorem matchTags (h : High F A v g) (sub : s ⊆ A) (small : ∀ i ∈ s, i<17)
    (cols : ∀ j ∈ J, col 16 j ∈ A) :
    wordsAt v (s.map g) (fill J (g ∘ col 16)) = observed F s J := by
  simp only [wordsAt,observed,fill,List.map_map,Function.comp_def]
  refine List.map_congr_left ?_
  intro i hi
  apply congrArg List.sum
  refine List.map_congr_left ?_
  intro j hj
  have l := small _ hi
  rw [h.ink _ (sub hi) _ (cols _ hj) (by unfold col; omega)]

theorem necessary (p : Base F 16 14 t u) (ht : t=U ∨ t=T) (ha : a<16)
    (high : Big F 31 (row a) 1) (nd : J.Nodup)
    (inside : ∀ j ∈ J, j<14 ∧ F (row a) (col 16 j)=1) :
    observed F ((wheel t a 1).map row) J ∈ patterns u J := by
  obtain ⟨d,l,sub,cy⟩ := rows p ht ha (by decide : 1 ∈ [1,2,3])
  obtain ⟨k,b,g,h,z⟩ := moveToBasis high cy d sub
  have w (j) (hj : j ∈ J) : j<14 ∧ col 16 j ∈ nbr F (List.range 31) (row a) 1 := by
    obtain ⟨r,e⟩ := inside _ hj
    exact ⟨r,(nbr_mem p.good).mpr ⟨List.mem_range.mpr (colLt r 16),Ne.symm (outsideRow ha j),e⟩⟩
  refine List.mem_flatMap.mpr ⟨k,b,List.mem_flatMap.mpr ⟨_,z,List.mem_map.mpr
    ⟨_,put (mapsOn p h sub l w) nd,matchTags h sub l (fun _ e => (w _ e).2)⟩⟩⟩
end Schur.Join.Rect.Profile
