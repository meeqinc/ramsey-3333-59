import WingTransport

/-! Recover every hypothesis of a closed window from the two full
neighbourhoods and three local degree conditions. -/
namespace Schur.Wing
open DoubleHit PentStar
variable {E : Edges} {V : List Nat} {z r a y i : Nat}
  {q : Window} {w : Nat → Nat}

theorem outerSmall {s : Bool} (h : outer s y) : y<27 := by
  unfold outer at h
  split at h <;> omega

namespace Canvas
variable (c : Canvas E V z r q w)
include c

theorem twoOrFive (s : Bool) (ha : a<16) (hy : outer s y) (hi : i<3)
    (big : enough E V w (q.vertex s a) (useColour s i))
    (same : onBoard E w (q.vertex s a) y = useColour s i) :
    (q.five s a i).length = 5 ∧
    ((fiber (onBoard E w y) (omitColour s) (q.five s a i)).length = 2 ∨
     (fiber (onBoard E w y) (omitColour s) (q.five s a i)).length = 5) := by
  let A := group E V z r s
  let x := w (q.vertex s a)
  let m := useColour s i
  let B := hit E m x A
  let R := nbr E V x m
  have center := c.centreOf s
  have av : A ⊆ V := vertices c.good _ _
  have g := c.good.neighbors center (omitColour s)
  have xa : x ∈ A := (c.line s).member _ ha
  have xv := av xa
  have outside : w y ∉ A := c.outside s hy
  have yv := c.member (Nat.lt_succ_of_lt (outerSmall hy))
  have diff : w y ≠ x := fun eq => outside (eq.symm ▸ xa)
  have yR : w y ∈ R := (nbr_mem c.good).mpr ⟨yv,diff,same⟩
  have n : B.length = 5 := hit_len.trans (Clebsch.regular g (by cases s <;> decide)
    (c.groupSize s) xa (useMember s hi))
  have outB : w y ∉ B := fun h => outside (mem_hit.mp h).1
  have perm : ((q.five s a i).map w).Perm B := c.fives s ha i
  refine ⟨by simpa only [List.length_map] using perm.length_eq.trans n,?_⟩
  rw [mapDeg perm outB]
  have mIn : m ∈ colours := List.mem_range.mpr (useSmall s hi)
  have clean : TwoAcross.Clean E B (omitColour s) := fun u hu v hv =>
    short c.good center _ _ (mem_hit.mp hu).1 _ (mem_hit.mp hv).1
  have large : 15 ≤ R.length :=
    Nat.le_trans big (Nat.le_of_eq (degree_list c.good m x xv))
  exact intoLarge (c.good.neighbors xv m) (by rw [List.length_erase_of_mem mIn];rfl)
    large (a:=x) (fun h => ((nbr_mem c.good).mp h).2.1 rfl)
    ((List.mem_erase_of_ne (useNe s hi)).mpr (by cases s <;> decide))
    (List.filter_sublist.nodup g.vertices) (overlap c.good A av m) clean n yR outB

end Canvas

theorem exclude (p : Roots E V z r)
    (high : ∀ x ∈ V, ∀ i j, i<4 → j<4 → i≠j →
      15 ≤ deg E V i x ∨ 15 ≤ deg E V j x)
    (another : ∃ x ∈ leftArm E V z, x ≠ r ∧ E r x ≠ 0 ∧ 15 ≤ deg E V 0 x)
    (full : ∀ x ∈ rightArm E V r, x ∉ leftArm E V z →
      deg E V 1 x < 15 → deg E V (E z x) x = 16) : False := by
  obtain ⟨q,w,c⟩ := p.prepare
  have closed : Closed q := sixClosed c.left.chart c.right.chart c.turn
  apply View.refute (E:=onBoard E w) (H:=enough E V w) _ closed
  constructor
  · exact fun _ _ ha hb => p.good.symm _ (c.member ha) _ (c.member hb)
  · exact fun _ _ ha hb ne => List.mem_range.mp
      (p.good.uses _ (c.member ha) _ (c.member hb) (c.separate ha hb ne))
  · intro a b d ha hb hd ab bd ad
    exact p.good.triangle _ (c.member (by omega : a<28)) _ (c.member (by omega : b<28))
      _ (c.member (by omega : d<28)) (c.separate (by omega) (by omega) ab)
      (c.separate (by omega) (by omega) ad) (c.separate (by omega) (by omega) bd)
  · intro s a b ha hb ne
    obtain ⟨h,l⟩ := (c.line s).col a b ha hb ne
    exact ⟨h,useSmall s l⟩
  · intro a lo hi
    unfold onBoard
    rw [c.at0]
    exact ((nbr_mem p.good).mp (c.rightPart lo hi)).2.2
  · exact fun _ => c.outermost
  · exact fun _ i j ha => high _ (c.member (Nat.lt_succ_of_lt ha)) i j
  · obtain ⟨x,xA,ne,off,h⟩ := another
    obtain ⟨a,l,t,e⟩ := c.findRow xA ne off
    exact ⟨a,l,t,by unfold enough;rw [e];exact h⟩
  · exact fun s _ _ _ => c.twoOrFive s
  intro a m l h ml ne low col
  apply c.rowWidth l h ml ne _ col
  have e := full _ (c.rightPart l h) (c.out a l h) (Nat.lt_of_not_ge low)
  unfold onBoard at col
  rw [c.at27] at col
  rwa [col] at e

end Schur.Wing
