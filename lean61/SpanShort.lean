import SpanFrame

/-! Only use genuine vertices when passing from the completed chart to
a neighbourhood of the original colouring. -/
namespace Schur.Span.Frame
open Wing PentStar DoubleHit
variable {E F : Edges} {V : List Nat} {z r a y i : Nat} {q : Window} {w : Nat → Nat}
  (c : Frame E F V z r q w)
include c

theorem safe (s : Bool) (ha : a<16) (hy : outer s y) (i : Nat)
    (h : here 3 (flag w z) (relevant q s a y i)) :
    w (q.vertex s a) ≠ z ∧ w y ≠ z ∧
    ∀ u ∈ hit F (useColour s i) (w (q.vertex s a)) (side E V z r s), u ≠ z := by
  cases s
  · exact ⟨c.notZ (c.left.member _ ha),c.live (h _ (by simp [relevant])),
      fun _ hu => c.notZ (mem_hit.mp hu).1⟩
  change 6≤y ∧ y<16 at hy
  refine ⟨c.live (h _ (by simp [relevant])),c.notZ (c.left.member y hy.2),?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ((c.fives true ha i).mem_iff.mpr hu)
  exact c.live (h _ (List.mem_cons_of_mem _ hv))

theorem star (n : 62≤V.length) (s : Bool) (ha : a<16) (hy : outer s y) (hi : i<3)
    (live : here 3 (flag w z) (relevant q s a y i))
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
  have lR : 15 ≤ R.length := Nat.le_trans (allHigh c.good (by decide) n xv mIn)
    (Nat.le_of_eq (degree_list c.good m x xv))
  exact intoLarge (c.good.neighbors xv m) (by rw [List.length_erase_of_mem mIn];rfl)
    lR (a:=x) (fun h => ((nbr_mem c.good).mp h).2.1 rfl)
    ((List.mem_erase_of_ne (useNe s hi)).mpr (by cases s <;> decide))
    (List.filter_sublist.nodup g.vertices) sub clean five yR outS

theorem impossible (n : 62≤V.length) : False := by
  let H : Nat → Nat → Prop := fun _ _ => True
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
    · exact fun _ _ _ _ _ _ _ => .inl trivial
    exact fun s _ _ _ ha hy hi live _ => c.star n s ha hy hi live
  apply model.impossible _ c.left.chart c.right.chart c.turn (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,fun _ _ _ _ _ => trivial,?_⟩
  all_goals intro h
  all_goals try contradiction
  intro a b _ ha _ hb ab da db
  exact c.separate ha hb ab (Eq.trans da (Eq.symm db))

end Schur.Span.Frame
