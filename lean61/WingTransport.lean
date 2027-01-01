import WingCanvas

/-! No counts are imported with the charts. Transfer the requested
fibres back to the original vertex labels by permutation. -/
namespace Schur.Wing
open DoubleHit
open Sixteen (paint)
variable {E : Edges} {V A L : List Nat} {z r a b i t y : Nat}
  {q : Window} {w f : Nat → Nat} {s : Bool}

theorem useInject (s : Bool) (i j : Nat) : useColour s i = useColour s j ↔ i=j := by
  cases i <;> cases j <;> cases s <;> simp [useColour]

theorem useMember (s : Bool) (h : i<3) : useColour s i ∈ colours.erase (omitColour s) := by
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> cases s <;> decide

theorem useNe (s : Bool) (h : i<3) : omitColour s ≠ useColour s i := by
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;> cases s <;> decide

theorem tileNames (p : Tile E A s t f) (n : A.Nodup) (l : A.length=16) :
    ((List.range 16).map f).Perm A := by
  have nd : ((List.range 16).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp at hi hj
    simpa using p.inj i j hi hj (Nat.ne_of_lt lt)
  apply (List.perm_ext_iff_of_nodup nd n).mpr
  intro v
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact p.member _ (List.mem_range.mp ha)
  intro h
  obtain ⟨a,ha,rfl⟩ := p.covers l h
  exact ⟨a,List.mem_range.mpr ha,rfl⟩

theorem mapDeg (perm : (L.map w).Perm A) (outside : w y ∉ A) :
    (fiber (onBoard E w y) i L).length = deg E A i (w y) := by
  rw [← hit_len,hit,←(perm.filter _).length_eq,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  have ne : w y ≠ w x := fun e =>
    outside (e.symm ▸ perm.mem_iff.mp (List.mem_map.mpr ⟨x,hx,rfl⟩))
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp,ne,onBoard]

namespace Canvas
variable (c : Canvas E V z r q w)
include c

theorem names (s : Bool) :
    ((List.range 16).map (w ∘ q.vertex s)).Perm (group E V z r s) :=
  tileNames (c.line s) (c.good.neighbors (c.centreOf s) (omitColour s)).vertices
    (c.groupSize s)

theorem fives (s : Bool) (ha : a<16) (i : Nat) :
    ((q.five s a i).map w).Perm
      (hit E (useColour s i) (w (q.vertex s a)) (group E V z r s)) := by
  rw [Window.five,List.map_map,hit]
  apply List.Perm.trans _ ((c.names s).filter _)
  rw [List.filter_map]
  apply List.Perm.of_eq
  apply congrArg (List.map _)
  apply List.filter_congr
  intro x hx
  have l := List.mem_range.mp hx
  by_cases e : a=x
  · subst x;simp
  have ne : w (q.vertex s a) ≠ w (q.vertex s x) := (c.line s).inj _ _ ha l e
  have col : E (w (q.vertex s a)) (w (q.vertex s x)) = useColour s (paint (q.chart s) a x) :=
    ((c.line s).col _ _ ha l e).1
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp,ne,col,Ne.symm e,useInject]

theorem rowWidth {x m : Nat} (lo : 16≤x) (hi : x<27) (hp : m < 4) (ne : m ≠ 1)
    (full : deg E V m (w x) = 16) (col : onBoard E w 27 x = m) :
    (fiber (onBoard E w x) m (List.range 16)).length = 5 := by
  have p : ((List.range 16).map w).Perm (leftArm E V z) := c.names false
  rw [mapDeg p (c.out x lo hi)]
  apply Charge.row c.good (by decide) (List.mem_range.mpr hp) (by decide) ne c.centre _ full
  apply (nbr_mem c.good).mpr
  exact ⟨c.member (by omega),c.noCentre hi,by rw [←c.at27];exact col⟩

end Canvas
end Schur.Wing
