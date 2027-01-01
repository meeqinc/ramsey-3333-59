import FanCoverage
import FanNames
import AxisReject

/-! A full neighbourhood must meet a full neighbourhood of a different
colour in the indicated five-point pattern. In the one-hole case the
exterior may contain vertices with two low colours. -/
namespace Schur.Fan
open Wing Span PentStar DoubleHit
variable {E F : Edges} {V P : List Nat} {z r i j : Nat}
  {q : Window} {w : Nat → Nat}

theorem shortImpossible (c : Span.Frame E F V z r q w) (n : V.length=61)
    (none : ¬SomeMix E V colours) : False := by
  have p : colours.length=4 := by decide
  have jp : 1 ∈ colours := by decide
  have zd : deg E V 1 z=16 := (degree_list c.good _ _ c.zv).trans c.aLen
  have law := fun {a} (ha : a ∈ leftArm E V z) => alone c.good p n none c.zv jp zd ha
  let H := enough E V w
  have model : Board q 3 (onBoard F w) H (flag w z) := by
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
    · intro a b k sel _ h l ne
      have t : a<16 := ((of_decide_eq_true (by simpa [chosen] using sel :
        decide (a<16 ∧ b≠1 ∧ k≠1) = true))).1
      apply Classical.byContradiction
      exact fun both => (law (c.left.member a t)).2.1
        ⟨b,List.mem_range.mpr h,k,List.mem_range.mpr l,ne,
          fun u => both (.inl u),fun u => both (.inr u)⟩
    exact fun s _ _ _ ha hy hi live => Axis.Short.star c s ha hy hi live
  apply expel model (complete c.left.chart c.right.chart c.turn).2 _ _ _
    (fun s _ _ ha hi => Axis.shortDirection c s ha hi)
  · intro _ a b k d e _ ha _ hb ab lk hk _ hd _ he kd ke de live edge ld le
    have na := c.live (live a (by simp))
    have nb := c.live (live b (by simp))
    have kp : k ∈ colours := List.mem_range.mpr hk
    have full := forced c.good p n (c.member ha) (List.mem_range.mpr hd)
      (List.mem_range.mpr he) de ld le kp kd ke
    have eq := (c.same _ _ na nb).symm.trans edge
    exact (alone c.good p n none (c.member ha) kp full
      ((nbr_mem c.good).mpr ⟨c.member hb,Ne.symm (c.separate ha hb ab),eq⟩)).1
  · intro _ a b k ha _ hb hk ne live low edge
    have na := c.notZ (c.left.member _ ha)
    have nb := c.live (live b (by simp))
    have av := c.member (by omega : a<27)
    have eq := (c.same _ _ na nb).symm.trans edge
    have f := (law (c.left.member a ha)).2.2.2 k
      ((List.mem_erase_of_ne ne).mpr (List.mem_range.mpr hk)) low
    exact (alone c.good p n none av jp f
      ((nbr_mem c.good).mpr ⟨c.member hb,Ne.symm (c.separate (by omega) hb (by omega)),eq⟩)).1
  intro _ a b _ ha _ hb ab da db
  exact c.separate ha hb ab (Eq.trans da (Eq.symm db))

theorem mixed (g : Good E V P) (p : P.length=4) (n : V.length=61) : SomeMix E V P := by
  apply Classical.byContradiction
  intro none
  obtain ⟨j,jp,_,z,zv,zd,_⟩ := pivot g p n
  have len : (nbr E V z j).length=16 := (degree_list g j z zv).symm.trans zd
  obtain ⟨r,ra⟩ := List.length_pos_iff_exists_mem.mp (show 0<(nbr E V z j).length by omega)
  have rv := vertices g z j ra
  obtain ⟨_,noLow,cap,_⟩ := alone g p n none zv jp zd ra
  have q : (P.erase j).length=3 := by rw [List.length_erase_of_mem jp,p]
  obtain ⟨i,ip⟩ := List.length_pos_iff_exists_mem.mp (show 0<(P.erase j).length by omega)
  obtain ⟨k,_,u⟩ := getOrder g p jp ip
  have pick : ∃ b ∈ P.erase j, 15 ≤ deg E V b r := by
    by_cases hi : 15≤deg E V i r
    · exact ⟨i,ip,hi⟩
    refine ⟨k,u.kp,Classical.byContradiction ?_⟩
    intro hk
    exact noLow ⟨i,List.mem_of_mem_erase ip,k,List.mem_of_mem_erase u.kp,u.ik,hi,hk⟩
  obtain ⟨b,bp,high⟩ := pick
  have exact15 := Nat.le_antisymm (cap _ bp) high
  have bj : b≠j := fun eq => g.colors.not_mem_erase (eq ▸ bp)
  obtain ⟨F,m⟩ := normal g p (List.mem_of_mem_erase bp) jp bj
  have eq := sameNbr g m.good zv (m.second _ zv)
  have nb : (rightArm F V r).length=15 :=
    (sameNbr g m.good rv (m.first _ rv)).length_eq.trans ((degree_list g _ _ rv).symm.trans exact15)
  obtain ⟨G,setting⟩ := extendSide m.good zv (eq.mem_iff.mpr ra) (eq.length_eq.trans len) nb
  obtain ⟨q,w,frame⟩ := setting.prepare
  exact shortImpossible frame n (fun h => none (m.pullMix h))

end Schur.Fan
