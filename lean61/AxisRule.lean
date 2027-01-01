import WingTile
import MeetFive

/-! For a pentagon omitting i in a good three-colouring on 15 or
16 vertices, at most one vertex can reverse the following rule.
If y sees a,b in colour i but not c, and ac and bc differ, then
yc has colour ab, with the exception fixed for the entire pentagon. -/
namespace Schur.Axis
open Sixteen TriangleTree DoubleHit TwoAcross
variable {E F : Edges} {V S P W : List Nat} {a b c i k t v y : Nat}
  {D : Nat → Prop} {f : Nat → Nat}

structure Rule (E : Edges) (V S : List Nat) (i : Nat) (D : Nat → Prop) : Prop where
  unique : ∀ a b, D a → D b → a=b
  test : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a≠b → a≠c → b≠c →
    ∀ y ∈ V, y ∉ S → E y a=i → E y b=i → E y c≠i → E a c≠E b c →
      (D c ↔ E y c≠E a b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem chartLaw (ht : t=U ∨ t=T) (ay : y<16)
    (ha : 1≤a ∧ a≤5) (hb : 1≤b ∧ b≤5) (hc : 1≤c ∧ c≤5)
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ya : paint t y a=0) (yb : paint t y b=0)
    (yc : paint t y c≠0) (diff : paint t a c≠paint t b c) :
    (t=T ∧ c=4 ↔ paint t y c≠paint t a b) := by
  have e : ∀ u : Bool, ∀ z : Fin 16, ∀ p q r : Fin 5,
      let n := if u then T else U
      let x := p.val+1
      let w := q.val+1
      let d := r.val+1
      x≠w → x≠d → w≠d →
      paint n z.val x=0 → paint n z.val w=0 → paint n z.val d≠0 →
      paint n x d≠paint n w d → (n=T ∧ d=4 ↔ paint n z.val d≠paint n x w) := by
    decide +kernel
  obtain ⟨u,eq⟩ : ∃ u : Bool, (if u then T else U)=t := by
    rcases ht with h|h
    · exact ⟨false,h.symm⟩
    exact ⟨true,h.symm⟩
  have h := e u ⟨y,ay⟩ ⟨a-1,by omega⟩ ⟨b-1,by omega⟩ ⟨c-1,by omega⟩
  dsimp only at h
  rw [eq, Nat.sub_add_cancel ha.1,Nat.sub_add_cancel hb.1,Nat.sub_add_cancel hc.1] at h
  exact h ab ac bc ya yb yc diff

theorem sixteen (g : Good E V P) (p : P.length=3) (n : V.length=16)
    (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V)
    (cl : Clean E S i) (sz : S.length=5) :
    ∃ D, Rule E V S i D := by
  obtain ⟨v,vv,out,occ⟩ := PentStar.occurs g p n ip sn sv cl sz
  obtain ⟨k,kp,ik⟩ : ∃ k ∈ P, i≠k := by
    apply Classical.byContradiction
    intro none
    have h : P ⊆ [i] := fun x hx => List.mem_singleton.mpr
      (Eq.symm (Classical.byContradiction (fun ne => none ⟨x,hx,ne⟩)))
    have := card_subset g.colors h
    simp [p] at this
  obtain ⟨t,f,ht,pos,root⟩ := place16 classify g p n ip kp ik vv
  have names (x : Nat) (h : x ∈ S) :
      ∃ j, (1≤j ∧ j≤5) ∧ f j=x := by
    obtain ⟨j,lt,rfl⟩ := pos.covers x (sv h)
    obtain ⟨_,ne,c⟩ := (nbr_mem g).mp (occ.mem_iff.mp h)
    have nz : j≠0 := fun e => ne (e ▸ root)
    refine ⟨j,⟨by omega,?_⟩,rfl⟩
    apply (Wing.rim (by simpa [Wing.charts] using ht) (by omega) lt).mp
    rw [←pos.colour 0 j (by decide) lt (Ne.symm nz),root,c]
    simp [relabel]
  let D := fun x => t=T ∧ f 4=x
  refine ⟨D,fun _ _ h k => h.2.symm.trans k.2,?_⟩
  intro x hx z hz w hw xz xw zw u hu outU xu zu wu diff
  obtain ⟨a,ha,rfl⟩ := names x hx
  obtain ⟨b,hb,rfl⟩ := names z hz
  obtain ⟨c,hc,rfl⟩ := names w hw
  obtain ⟨y,hy,rfl⟩ := pos.covers u hu
  have ya : y≠a := fun e => outU (e ▸ hx)
  have yb : y≠b := fun e => outU (e ▸ hz)
  have yc : y≠c := fun e => outU (e ▸ hw)
  have ab : a≠b := fun e => xz (congrArg f e)
  have ac : a≠c := fun e => xw (congrArg f e)
  have bc : b≠c := fun e => zw (congrArg f e)
  have al : a<16 := by omega
  have bl : b<16 := by omega
  have dl : c<16 := by omega
  have uc : f y ≠ f c := pos.distinct _ _ hy dl yc
  have d := chartLaw ht hy ha hb hc ab ac bc (by
      rw [←pos.colour y a hy al ya,xu];simp [relabel]) (by
      rw [←pos.colour y b hy bl yb,zu];simp [relabel]) (by
      rw [←pos.colour y c hy dl yc];simp [relabel,wu];split <;> decide) (by
      rw [←pos.colour a c al dl ac,←pos.colour b c bl dl bc]
      exact fun e => diff (TriangleTree.inj p ip kp ik
        (g.uses _ (sv hx) _ (sv hw) xw) (g.uses _ (sv hz) _ (sv hw) zw) e))
  rw [←pos.colour y c hy dl yc,←pos.colour a b al bl ab] at d
  have idx : f 4=f c ↔ c=4 := ⟨fun e => Eq.symm (Classical.byContradiction
    (fun ne => pos.distinct 4 c (by decide) dl ne e)),fun e => congrArg f e.symm⟩
  change t=T ∧ f 4=f c ↔ _
  rw [idx,d]
  exact ⟨fun h e => h (congrArg (relabel i k) e),fun h e => h (TriangleTree.inj p ip kp ik
    (g.uses _ hu _ (sv hw) uc) (g.uses _ (sv hx) _ (sv hz) xz) e)⟩

theorem large (g : Good E V P) (p : P.length=3) (n : 15≤V.length) (fresh : v ∉ V)
    (ip : i ∈ P) (sn : S.Nodup) (sv : S ⊆ V) (cl : Clean E S i) (sz : S.length=5) :
    ∃ D, Rule E V S i D := by
  have cap := three g p
  by_cases eq : V.length=16
  · exact sixteen g p eq ip sn sv cl sz
  have len : V.length=15 := by omega
  obtain ⟨F,⟨ext,same⟩,_⟩ := Lift15.completion g p len fresh
  obtain ⟨D,u⟩ := sixteen ext p (by simp [len]) ip sn
    (fun _ h => List.mem_cons_of_mem _ (sv h)) (by
      intro a ha b hb ab
      rw [same a (sv ha) b (sv hb)]
      exact cl a ha b hb ab) sz
  refine ⟨D,u.unique,?_⟩
  intro a ha b hb c hc ab ac bc y hy out ya yb yc diff
  have h := u.test a ha b hb c hc ab ac bc y (List.mem_cons_of_mem _ hy) out
  rw [same y hy a (sv ha),same y hy b (sv hb),same y hy c (sv hc),
    same a (sv ha) c (sv hc),same b (sv hb) c (sv hc),same a (sv ha) b (sv hb)] at h
  exact h ya yb yc diff

end Schur.Axis
