import SpanNoMix

/-! Removal of the mixed case leaves a unique full colour at every
vertex and degree at least 15 everywhere. Finish the neighbourhood
of size 15 by a single marked vertex. We use z itself as its name
and never apply the ambient no-triangle property to this name in
the completed colouring. -/
namespace Schur.Span
open Wing PentStar
variable {E F : Edges} {V P : List Nat} {z r i j x y : Nat}

theorem onlyFull (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (zv : z ∈ V) (jp : j ∈ P) (jz : deg E V j z=16)
    (ip : i ∈ P) (iz : deg E V i z=16) : i=j := by
  obtain ⟨r,ra⟩ := List.length_pos_iff_exists_mem.mp
    (show 0 < (nbr E V z j).length by rw [nbr,←degree_list g _ _ zv,jz];decide)
  have rv := vertices g z j ra
  obtain ⟨k,kp,d⟩ := fullOne g p n rv
  have ksj := noMix g p n jp zv jz ra kp d
  subst k
  exact noMix g p n jp rv d (Charge.reverseNbr g zv ra) ip iz

theorem allHigh (g : Good E V P) (p : P.length=4) (n : 62≤V.length)
    (zv : z ∈ V) (ip : i ∈ P) : 15≤deg E V i z := by
  obtain ⟨j,jp,d⟩ := fullOne g p n zv
  by_cases eq : i=j
  · rw [eq,d];decide
  apply Classical.byContradiction
  intro low
  obtain ⟨k,kp,_,dk⟩ := otherFull g p n zv jp ((List.mem_erase_of_ne eq).mpr ip) low
  exact g.colors.not_mem_erase
    ((onlyFull g p n zv jp d (List.mem_of_mem_erase kp) dk) ▸ kp)

abbrev large (E : Edges) (V : List Nat) (z r : Nat) := z :: rightArm E V r

structure Setting (E F : Edges) (V : List Nat) (z r : Nat) : Prop where
  good : Good E V colours
  zv : z ∈ V
  row : r ∈ leftArm E V z
  aLen : (leftArm E V z).length=16
  bLen : (large E V z r).length=16
  symm : ∀ x ∈ V, ∀ y ∈ V, F x y=F y x
  uses : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → F x y ∈ colours
  same : ∀ a b, a≠z → b≠z → F a b=E a b
  gr : Good F (large E V z r) (colours.erase 0)

theorem extendSide (g : Good E V colours) (zv : z ∈ V)
    (ra : r ∈ leftArm E V z)
    (al : (leftArm E V z).length=16) (bl : (rightArm E V r).length=15) :
    ∃ F, Setting E F V z r := by
  let B := rightArm E V r
  let R := z :: B
  obtain ⟨rv,_,zr⟩ := (nbr_mem g).mp ra
  have fresh : z ∉ B := by
    intro h
    have rz := ((nbr_mem g).mp h).2.2
    have := g.symm z zv r rv
    omega
  obtain ⟨G,⟨gr,agree⟩,_⟩ := Lift15.completion (g.neighbors rv 0) (by decide) bl fresh
  let F := fun a b => if a ∈ R ∧ b ∈ R then G a b else E a b
  have on (a) (ha : a ∈ R) (b) (hb : b ∈ R) : F a b=G a b :=
    ite_eq_left ⟨ha,hb⟩
  have sym (a) (ha : a ∈ V) (b) (hb : b ∈ V) : F a b=F b a := by
    by_cases u : a ∈ R ∧ b ∈ R
    · rw [on _ u.1 _ u.2,on _ u.2 _ u.1,gr.symm _ u.1 _ u.2]
    have v : ¬(b ∈ R ∧ a ∈ R) := fun y => u ⟨y.2,y.1⟩
    unfold F
    rw [ite_eq_right u,ite_eq_right v,g.symm _ ha _ hb]
  refine ⟨F,g,zv,ra,al,by rw [large,List.length_cons,bl],sym,?_,?_,?_⟩
  · intro a ha b hb ne
    unfold F
    split
    · rename_i h
      exact List.mem_of_mem_erase (gr.uses _ h.1 _ h.2 ne)
    exact g.uses _ ha _ hb ne
  · intro a b az bz
    unfold F
    split
    · rename_i h
      exact agree _ ((List.mem_cons.mp h.1).resolve_left az)
        _ ((List.mem_cons.mp h.2).resolve_left bz)
    rfl
  refine ⟨gr.vertices,gr.colors,?_,?_,?_⟩
  · intro a ha b hb
    rw [on _ ha _ hb,on _ hb _ ha,gr.symm _ ha _ hb]
  · intro a ha b hb ne
    rw [on _ ha _ hb]
    exact gr.uses _ ha _ hb ne
  intro a ha b hb c hc ab ac bc
  rw [on _ ha _ hb,on _ ha _ hc,on _ hb _ hc]
  exact gr.triangle _ ha _ hb _ hc ab ac bc

namespace Setting
variable (p : Setting E F V z r)
include p

theorem notZ (h : x ∈ leftArm E V z) : x≠z := ((nbr_mem p.good).mp h).2.1

theorem rv : r ∈ V := vertices p.good _ _ p.row

omit p in
theorem old (h : x ∈ large E V z r) (ne : x≠z) : x ∈ rightArm E V r :=
  (List.mem_cons.mp h).resolve_left ne

theorem inV (h : x ∈ large E V z r) : x ∈ V :=
  (List.mem_cons.mp h).elim (fun e => e.symm ▸ p.zv) (fun u => vertices p.good r 0 u)

theorem gl : Good F (leftArm E V z) (colours.erase 1) := by
  have u := p.good.neighbors p.zv 1
  refine ⟨u.vertices,u.colors,?_,?_,?_⟩
  · intro a ha b hb
    rw [p.same _ _ (p.notZ ha) (p.notZ hb),p.same _ _ (p.notZ hb) (p.notZ ha),u.symm _ ha _ hb]
  · intro a ha b hb ne
    rw [p.same _ _ (p.notZ ha) (p.notZ hb)]
    exact u.uses _ ha _ hb ne
  intro a ha b hb c hc ab ac bc
  rw [p.same _ _ (p.notZ ha) (p.notZ hb),p.same _ _ (p.notZ ha) (p.notZ hc),
    p.same _ _ (p.notZ hb) (p.notZ hc)]
  exact u.triangle _ ha _ hb _ hc ab ac bc

theorem shared (h : x ∈ leftArm E V z) :
    x ∈ large E V z r ↔ x≠r ∧ F r x=0 := by
  rw [p.same _ _ (p.notZ p.row) (p.notZ h)]
  constructor
  · exact fun v => ((nbr_mem p.good).mp (old v (p.notZ h))).2
  exact fun ⟨d,e⟩ => List.mem_cons_of_mem _ ((nbr_mem p.good).mpr
    ⟨vertices p.good _ _ h,d,e⟩)

end Setting
end Schur.Span
