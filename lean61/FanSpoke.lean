import FanShort

/-! For two full charts, find a marked vertex with a degree-16
edge to the corresponding centre. On the first side the edge to
the other centre is full at that vertex too. -/
namespace Schur.Fan
open Wing Span PentStar DoubleHit Sixteen
variable {E F : Edges} {V P : List Nat} {z r i j a b k t : Nat}
  {q : Window} {w : Nat → Nat}

theorem radial (ht : t ∈ charts) (ha : 1≤a) (hb : a<16) :
    useColour false (paint t 0 a) = if a≤5 then 0 else if a≤10 then 2 else 3 := by
  have both : ∀ v : Fin 16, 1≤v.val →
      let i := v.val
      let k := if i≤5 then 0 else if i≤10 then 2 else 3
      useColour false (paint U 0 i)=k ∧ useColour false (paint T 0 i)=k := by
    decide +kernel
  have yes := both ⟨a,hb⟩ ha
  simp [charts] at ht
  rcases ht with rfl|rfl
  · exact yes.1
  exact yes.2

theorem withPair (c : Canvas E V z r q w) (n : V.length=61)
    (sel : chosen 0 a i j) (u : a<27) (h : i<4) (l : j<4) (ij : i≠j)
    (lo : ¬15≤deg E V i (w a)) (lj : ¬15≤deg E V j (w a)) :
    Hit E V colours z r 1 0 := by
  have ip : i ∈ colours := List.mem_range.mpr h
  have jp : j ∈ colours := List.mem_range.mpr l
  have av := c.member (Nat.lt_succ_of_lt u)
  have mr : Mark E V colours (w a) := ⟨i,ip,j,jp,ij,lo,lj⟩
  have f := fun {k} (kp : k ∈ colours) =>
    forced c.good (by decide) n av ip jp ij lo lj kp
  simp only [chosen,show ¬(0:Nat)=3 by decide,ite_false,decide_eq_true_eq] at sel
  by_cases small : a<16
  · have pos : 1≤a := by omega
    have diff : w a≠r := by rw [←c.at0];exact c.left.inj _ _ small (by decide) (by omega)
    have edge : E r (w a)=if a≤5 then 0 else if a≤10 then 2 else 3 := by
      rw [←c.at0,(c.left.col _ _ (by decide) small (by omega)).1,radial c.left.chart pos small]
    refine .inl ⟨w a,c.left.member _ small,diff,mr,
      f (by decide : 1 ∈ colours) (by omega) (by omega),?_⟩
    have rp : E r (w a) ∈ colours :=
      c.good.uses _ (vertices c.good _ _ c.row) _ av (Ne.symm diff)
    apply f rp <;> rw [edge] <;> split <;> first | omega | split <;> omega
  have i1 : i=1 := by omega
  exact .inr ⟨w a,c.rightPart (by omega) u,mr,
    f (by decide : 0 ∈ colours) (by omega) (by omega),by rw [←i1];exact lo⟩

theorem full (p : Roots E V z r) (n : V.length=61) : Hit E V colours z r 1 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨q,w,c⟩ := p.prepare
  have xv : ∀ x, x<27 → w x ∈ V := fun _ h => c.member (Nat.lt_succ_of_lt h)
  have ne : ∀ x y, x<27 → y<27 → x≠y → w x ≠ w y :=
    fun _ _ h l => c.separate (Nat.lt_succ_of_lt h) (Nat.lt_succ_of_lt l)
  apply expel (m:=0) (D:=fun _ => False) (E:=onBoard E w) (H:=enough E V w)
    _ (complete c.left.chart c.right.chart c.turn).1 (by intro; contradiction)
    (by intro; contradiction) (by intro; contradiction)
    (fun s _ _ ha hi => Axis.fullDirection c s ha hi)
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
  · intro a i j sel u h l ij
    apply Classical.byContradiction
    intro both
    exact bad (withPair c n sel u h l ij (fun e => both (.inl e)) (fun e => both (.inr e)))
  exact fun s _ _ _ ha ho hi _ => c.twoOrFive s ha ho hi

theorem Mix.hit (m : Mix E V P z r j i) (g : Good E V P) (p : P.length=4)
    (n : V.length=61) : Hit E V P z r j i := by
  obtain ⟨F,k⟩ := normal g p m.ip m.jp m.ij
  have rv := vertices g _ _ m.ra
  have eq := sameNbr g k.good m.zv (k.second _ m.zv)
  have eq' := sameNbr g k.good rv (k.first _ rv)
  have roots : Roots F V z r := ⟨k.good,m.zv,eq.mem_iff.mpr m.ra,
    eq.length_eq.trans ((degree_list g _ _ m.zv).symm.trans m.zd),
    eq'.length_eq.trans ((degree_list g _ _ rv).symm.trans m.rd)⟩
  exact k.pullHit p n m.zv rv (full roots n)

end Schur.Fan
