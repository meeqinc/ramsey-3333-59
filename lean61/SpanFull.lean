import SpanCover
import WingPick

/-! Both neighbourhoods have size 16. The only degree budget needed
away from their centres is that two distinct colours cannot both have
degree at most 14. -/
namespace Schur.Span
open Wing PentStar
variable {E : Edges} {V P : List Nat} {z r a b i j m t : Nat}
  {q : Window} {w : Nat → Nat} {D : Nat → Prop}

theorem pairHigh (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (xv : a ∈ V) (ip : i ∈ P) (jp : j ∈ P) (ne : i ≠ j) :
    15 ≤ deg E V i a ∨ 15 ≤ deg E V j a := by
  have := pairLower g p xv ip jp ne
  omega

theorem fullStrip (c : Canvas E V z r q w) (n : 62≤V.length) (m) (D : Nat → Prop) :
    Strip q m (onBoard E w) (enough E V w) D := by
  have xv : ∀ x, x<27 → w x ∈ V := fun _ h => c.member (Nat.lt_succ_of_lt h)
  have ne : ∀ x y, x<27 → y<27 → x≠y → w x ≠ w y :=
    fun _ _ h l => c.separate (Nat.lt_succ_of_lt h) (Nat.lt_succ_of_lt l)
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
  · exact fun _ _ _ hv i j d => pairHigh c.good (by decide) n (xv _ hv)
      (List.mem_range.mpr i) (List.mem_range.mpr j) d
  exact fun s _ _ _ ha ho hi _ => c.twoOrFive s ha ho hi

theorem fourLinks (c : Canvas E V z r q w) (lo : 11≤a) (h : a<16)
    (big : enough E V w a 3) (col : onBoard E w 0 a=3) :
    4 ≤ (fiber (fun j => onBoard E w a (q.vertex true j)) 3 (List.range 16)).length := by
  have p := c.names true
  have e : ((List.range 16).map (q.vertex true) |>.map w).Perm (rightArm E V r) := by
    rw [List.map_map];exact p
  have d := mapDeg (E:=E) (i:=3) e (c.leftPart (by omega : 6≤a) h)
  unfold fiber at d ⊢
  rw [List.filter_map,List.length_map] at d
  apply Nat.le_trans _ (Nat.le_of_eq d.symm)
  have xv := c.member (by omega : a<28)
  have rx : w a ∈ nbr E V r 3 := by
    rw [←c.at0]
    exact (nbr_mem c.good).mpr ⟨xv,c.separate (by omega) (by decide) (by omega),col⟩
  have d₁ := Charge.threeDegree (c.good.neighbors xv 3) (by decide)
    (by decide : 0 ∈ colours.erase 3) (Charge.reverseNbr c.good c.rowMem rx)
  have l : 15 ≤ (nbr E V (w a) 3).length :=
    Nat.le_trans big (Nat.le_of_eq (degree_list c.good 3 _ xv))
  unfold rightArm
  rw [Charge.interchange c.good c.rowMem xv]
  unfold nbr at *
  omega

set_option maxRecDepth 4096 in
theorem lastColour (ht : t ∈ charts) (a : Nat) (ha : a<16) (ne : 0 ≠ a)
    (col : Sixteen.paint t 0 a = 2) : 11≤a := by
  have list : ∀ t ∈ charts, ∀ a : Fin 16, 0 ≠ a.val →
      Sixteen.paint t 0 a.val=2 → 11≤a.val := by
    simp only [charts,List.forall_mem_cons]
    decide +kernel
  exact list t ht ⟨a,ha⟩ ne col

theorem force (p : Roots E V z r) (n : 62≤V.length)
    {x y : Nat} (xa : x ∈ leftArm E V z) (ya : y ∈ leftArm E V z)
    (xr : x ≠ r) (yr : y ≠ r) (rx : E r x=0) (ry : E r y=3)
    (h₂ : 15 ≤ deg E V 2 x) (h₀ : 15 ≤ deg E V 0 y)
    (h₃ : 15 ≤ deg E V 3 y) : False := by
  obtain ⟨q,w,c⟩ := p.prepare
  let H := enough E V w
  let mark := fun a => H a 0 ∧ H a 3
  apply (fullStrip c n 1 mark).impossible _ c.left.chart c.right.chart c.turn (by decide)
  refine ⟨fun _ _ _ _ h => h,?_,?_,fun _ _ => fourLinks c,?_,?_,?_,?_⟩
  · intro _
    obtain ⟨i,hi,e⟩ := c.left.covers c.leftLen xa
    have l : 1≤i := by
      have ne : i ≠ 0 := fun a => xr (e.symm.trans ((congrArg w a).trans c.at0))
      omega
    refine ⟨i,l,(c.left.atRoot l hi).mp ?_,?_⟩
    · rw [c.at0,e,rx];rfl
    unfold enough
    rwa [e]
  · intro _
    obtain ⟨j,hj,e⟩ := c.left.covers c.leftLen ya
    have ne : 0 ≠ j := fun a => yr (e.symm.trans ((congrArg w a.symm).trans c.at0))
    have edge := (c.left.col 0 j (by decide) hj ne).1
    rw [c.at0,e,ry] at edge
    have val : Sixteen.paint q.t 0 j = 2 := (useInject false _ 2).mp edge.symm
    refine ⟨j,lastColour c.left.chart j hj ne val,hj,?_⟩
    unfold mark H enough
    rw [e]
    exact ⟨h₀,h₃⟩
  all_goals intro h;contradiction

theorem thick (p : Roots E V z r) (n : 62≤V.length)
    {x : Nat} (xa : x ∈ leftArm E V z) (xr : x ≠ r)
    (off : E r x ≠ 0) (big : 15 ≤ deg E V 0 x)
    (allBut : ∀ a ∈ rightArm E V r, ∀ b ∈ rightArm E V r, a≠b →
      15 ≤ deg E V 1 a ∨ 15 ≤ deg E V 1 b) : False := by
  obtain ⟨q,w,c⟩ := p.prepare
  apply (fullStrip c n 2 (fun _ => False)).impossible _
    c.left.chart c.right.chart c.turn (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals intro h
  all_goals try contradiction
  · obtain ⟨i,l,t,e⟩ := c.findRow xa xr off
    exact ⟨i,l,t,by unfold enough;rw [e];exact big⟩
  intro a b l t u v ab
  exact allBut _ (c.rightPart (by omega) t) _ (c.rightPart (by omega) v)
    (c.separate (by omega) (by omega) ab)

end Schur.Span
