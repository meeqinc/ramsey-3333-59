import AxisTransport

/-! The two windows around a full neighbourhood. -/
namespace Schur.Axis
open Wing Span PentStar DoubleHit
variable {E F : Edges} {V P : List Nat} {z r a y i : Nat}
  {q : Window} {w : Nat → Nat}

def Wide (E : Edges) (V P : List Nat) : Prop :=
  ∀ a ∈ V, ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 15 ≤ deg E V i a ∨ 15 ≤ deg E V j a

theorem noFull (p : Roots E V z r) (wide : Wide E V colours) : False := by
  obtain ⟨q,w,c⟩ := p.prepare
  have xv : ∀ x, x<27 → w x ∈ V := fun _ h => c.member (Nat.lt_succ_of_lt h)
  have ne : ∀ x y, x<27 → y<27 → x≠y → w x ≠ w y :=
    fun _ _ h l => c.separate (Nat.lt_succ_of_lt h) (Nat.lt_succ_of_lt l)
  apply Axis.exclude (m:=0) (D:=fun _ => False) (E:=onBoard E w) (H:=enough E V w)
    _ c.left.chart c.right.chart c.turn (Or.inl rfl) (by intro; contradiction)
    (by intro; contradiction) (fun s _ _ ha hi => fullDirection c s ha hi)
  constructor
  · exact fun _ _ ha hb => c.good.symm _ (xv _ ha) _ (xv _ hb)
  · exact fun _ _ ha hb ab => List.mem_range.mp
      (c.good.uses _ (xv _ ha) _ (xv _ hb) (ne _ _ ha hb ab))
  · exact fun _ _ _ ha hb hc ab bc ac _ => c.good.triangle _ (xv _ ha)
      _ (xv _ hb) _ (xv _ hc) (ne _ _ ha hb ab) (ne _ _ ha hc ac) (ne _ _ hb hc bc)
  · intro s a b ha hb ab
    obtain ⟨col,l⟩ := (c.line s).col _ _ ha hb ab
    exact ⟨col,useSmall s l⟩
  · intro a l h _
    unfold onBoard
    rw [c.at0]
    exact ((nbr_mem c.good).mp (c.rightPart l h)).2.2
  · exact fun _ _ _ hv i j d => wide _ (xv _ hv) _
      (List.mem_range.mpr i) _ (List.mem_range.mpr j) d
  exact fun s _ _ _ ha ho hi _ => c.twoOrFive s ha ho hi

namespace Short
variable (c : Frame E F V z r q w)
include c

theorem star (s : Bool) (ha : a<16) (hy : outer s y) (hi : i<3)
    (live : here 3 (flag w z) (relevant q s a y i))
    (big : enough E V w (q.vertex s a) (useColour s i))
    (same : onBoard F w (q.vertex s a) y = useColour s i) :
    (q.five s a i).length = 5 ∧
    ((fiber (onBoard F w y) (omitColour s) (q.five s a i)).length = 2 ∨
     (fiber (onBoard F w y) (omitColour s) (q.five s a i)).length = 5) := by
  let A := side E V z r s
  let x := w (q.vertex s a)
  let m := useColour s i
  let S := hit F m x A
  let R := nbr E V x m
  have av : A ⊆ V := c.inAmbient s
  have g := c.small s
  have xa : x ∈ A := (c.line s).member a ha
  have xv := av xa
  have out : w y ∉ A := c.outside s hy
  have yv := c.member (outerSmall hy)
  have diff : w y ≠ x := fun e => out (e.symm ▸ xa)
  obtain ⟨nx,ny,nu⟩ := c.safe s ha hy i live
  have yR : w y ∈ R := (nbr_mem c.good).mpr ⟨yv,diff,(c.same _ _ nx ny).symm.trans same⟩
  have l : A.length=16 := by cases s;exact c.aLen;exact c.bLen
  have five : S.length=5 := hit_len.trans (Clebsch.regular g (by cases s <;> decide)
    l xa (useMember s hi))
  have outS : w y ∉ S := fun h => out (mem_hit.mp h).1
  have perm : ((q.five s a i).map w).Perm S := c.fives s ha i
  refine ⟨by simpa only [List.length_map] using perm.length_eq.trans five,?_⟩
  rw [mapDeg perm outS]
  have transfer : deg F S (omitColour s) (w y) = deg E S (omitColour s) (w y) := by
    apply total_eq
    intro u hu
    unfold bit
    rw [c.same _ _ ny (nu u hu)]
  rw [transfer]
  have mIn : m ∈ colours := List.mem_range.mpr (useSmall s hi)
  have sub : S ⊆ R := by
    intro u hu
    obtain ⟨ua,ne,eq⟩ := mem_hit.mp hu
    exact (nbr_mem c.good).mpr ⟨av ua,Ne.symm ne,(c.same _ _ nx (nu u hu)).symm.trans eq⟩
  have clean : TwoAcross.Clean E S (omitColour s) := by
    intro u hu v hv ne
    rw [←c.same _ _ (nu _ hu) (nu _ hv)]
    exact cleanSide g _ (mem_hit.mp hu).1 _ (mem_hit.mp hv).1 ne
  have lR : 15 ≤ R.length := Nat.le_trans big
    (Nat.le_of_eq (degree_list c.good m x xv))
  exact intoLarge (c.good.neighbors xv m) (by rw [List.length_erase_of_mem mIn];rfl)
    lR (a:=x) (fun h => ((nbr_mem c.good).mp h).2.1 rfl)
    ((List.mem_erase_of_ne (useNe s hi)).mpr (by cases s <;> decide))
    (List.filter_sublist.nodup g.vertices) sub clean five yR outS

end Short

theorem noShort (c : Frame E F V z r q w) (wide : Wide E V colours)
    (mono : ∀ a ∈ leftArm E V z, ∀ b ∈ V, a≠b → ∀ k ∈ colours, k≠1 →
       ¬ 15 ≤ deg E V k a → E a b=1 → 15 ≤ deg E V 1 b) : False := by
  let H := enough E V w
  have model : Strip q 3 (onBoard F w) H (flag w z) := by
    constructor
    · exact fun _ _ ha hb => c.symm _ (c.member ha) _ (c.member hb)
    · exact fun _ _ ha hb ne => List.mem_range.mp
        (c.uses _ (c.member ha) _ (c.member hb) (c.separate ha hb ne))
    · intro a b d ha hb hd ab bd ad live
      have na := c.live (live a (by simp))
      have nb := c.live (live b (by simp))
      have nd := c.live (live d (by simp))
      unfold onBoard
      rw [c.same _ _ na nb,c.same _ _ na nd,c.same _ _ nb nd]
      exact c.good.triangle _ (c.member ha) _ (c.member hb) _ (c.member hd)
        (c.separate ha hb ab) (c.separate ha hd ad) (c.separate hb hd bd)
    · intro s a b ha hb ab
      obtain ⟨col,l⟩ := (c.line s).col _ _ ha hb ab
      exact ⟨col,useSmall s l⟩
    · intro a lo hi here
      have ne := c.live (here a (by simp))
      unfold onBoard
      rw [c.at0,c.same _ _ (c.notZ c.row) ne]
      exact ((nbr_mem c.good).mp (Setting.old (c.rightPart lo hi) ne)).2.2
    · exact fun _ _ _ hv i j d => wide _ (c.member hv) _
        (List.mem_range.mpr i) _ (List.mem_range.mpr j) d
    exact fun s _ _ _ ha hy hi live => Short.star c s ha hy hi live
  apply Axis.exclude model c.left.chart c.right.chart c.turn (Or.inr rfl) _ _
    (fun s _ _ ha hi => shortDirection c s ha hi)
  · intro _ a b k ha lo hb hk ne live low edge
    have na := c.notZ (c.left.member _ ha)
    have nb := c.live (live b (by simp))
    apply mono _ (c.left.member a ha) _ (c.member hb) (c.separate (by omega) hb (by omega))
      k (List.mem_range.mpr hk) ne low
    exact (c.same _ _ na nb).symm.trans edge
  intro _ a b _ ha _ hb ab da db
  exact c.separate ha hb ab (Eq.trans da (Eq.symm db))

end Schur.Axis
