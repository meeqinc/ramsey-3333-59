import ContactMoves

/-! Reducing to five X-T frames. A change of j and k makes a fresh
choice of the third chart mandatory. No condition on that chart
is carried across this step. -/
namespace Schur.Join.Contact
open Sixteen TriangleTree Orbit
variable {G : F59} {s c r i j k x t h : Nat} {f w : Nat → Nat} {W : List Nat}

theorem permuteOn {E : Edges} {V P : List Nat} {i' j' : Nat} {z π : Nat → Nat}
    (g : Good E V P) (u : Change 16 t 16 t z π) (p : Placed E V i j t 16 f)
    (r : ∀ a ∈ P, relabel i' j' a = π (relabel i j a)) :
    Placed E V i' j' t 16 (f ∘ z) := by
  let em := u.points
  refine ⟨fun _ a => p.member _ (em.lt _ a),
    fun a b ha hb ne => p.distinct _ _ (em.lt a ha) (em.lt b hb) (em.ne a b ha hb ne),?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,ea⟩ := p.covers _ hv
    obtain ⟨b,hb,eb⟩ := Sixteen.covers (V:=List.range 16) List.length_range
      (fun j hj => List.mem_range.mpr (em.lt j hj)) em.ne a (List.mem_range.mpr ha)
    exact ⟨b,hb,by simp [eb,ea]⟩
  intro a b ha hb ne
  have d := g.uses _ (p.member _ (em.lt a ha)) _ (p.member _ (em.lt b hb))
    (p.distinct _ _ (em.lt a ha) (em.lt b hb) (em.ne a b ha hb ne))
  rw [Function.comp_apply,Function.comp_apply,r _ d,
    p.colour _ _ (em.lt a ha) (em.lt b hb) (em.ne a b ha hb ne),u.colours a b ha hb ne]

theorem flipNames (p : G.Triple c i j k) : G.Triple c i k j :=
  ⟨p.cp,p.ip,p.kp,p.jp,p.ik,p.ij,Ne.symm p.jk,
    fun a ap => by rcases p.covers a ap with h|h|h|h <;> simp [h],
    fun f => by rw [p.eq]; omega⟩

theorem Both.reverse {z u : Nat → Nat} (p : Both G s c r i j k x t f w)
    (cx : Change 16 x 16 x u reverseX) (ct : Change 16 t 16 t z reverseT)
    (zero : z 0 = 0) : Both G s c r i k j x t (f ∘ u) (w ∘ z) := by
  have col := p.colors
  have cj := col.rotate.ci
  have ck := col.rotate.rotate.ci
  have ij := col.ij
  have ik := col.ik
  have jk := col.jk
  refine ⟨flipNames col,p.sv,p.rv,p.solo,p.full,p.ux,p.ut,?_,?_,by simp [zero,p.root]⟩
  · apply permuteOn (G.good.neighbors p.rv i) cx p.rows
    intro a ap
    rcases col.covers a (List.mem_of_mem_erase ap) with rfl|rfl|rfl|rfl
    · simp [relabel,reverseX,cj,ck]
    · exact (G.good.colors.not_mem_erase ap).elim
    · simp [relabel,reverseX,jk,Ne.symm cj]
    simp [relabel,reverseX,Ne.symm jk,Ne.symm ck]
  apply permuteOn (G.good.neighbors p.sv c) ct p.mark
  intro a ap
  rcases col.covers a (List.mem_of_mem_erase ap) with rfl|rfl|rfl|rfl
  · exact (G.good.colors.not_mem_erase ap).elim
  · simp [relabel,reverseT]
  · simp [relabel,reverseT,Ne.symm ij,jk]
  simp [relabel,reverseT,Ne.symm ik,Ne.symm jk]

def Frame (G : F59) (s c r i j k m : Nat) : Prop :=
  ∃ f w, Both G s c r i j k (fx m) (ft m) f w ∧ (origin m).map f = L.map w

theorem Both.reduce (p : Both G s c r i j k x t f w)
    (eq : W.map f = L.map w) (ok : valid x t W h) :
    label h ∈ indices ∧ (Frame G s c r i j k (label h) ∨ Frame G s c r i k j (label h)) := by
  simp only [valid,valid.decides,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨inside,hx⟩,ht⟩,root⟩,em⟩,ux⟩,ut⟩ := ok
  have names := project eq em
  refine ⟨inside,?_⟩
  unfold Frame
  rw [hx,ht]
  cases a : switch h
  · simp only [a,Bool.false_eq_true,ite_false] at ux ut
    exact .inl ⟨_,_,⟨p.colors,p.sv,p.rv,p.solo,p.full,p.ux,p.ut,
      (test_ok ux).ordinary p.rows,(test_ok ut).ordinary p.mark,
      by simp [root,p.root]⟩,names⟩
  simp only [a,ite_true] at ux ut
  exact .inr ⟨_,_,p.reverse (test_ok ux) (test_ok ut) root,names⟩

theorem fiveFrames (cross : G.CrossAt 16 G.One) :
    ∃ s c r i j k, ∃ m ∈ indices, Frame G s c r i j k m := by
  obtain ⟨s,c,r,i,j,k,x,t,f,w,p,first⟩ := anchored cross
  obtain ⟨u,b,eq,n,a⟩ := p.word first
  obtain ⟨h,ok⟩ := getMove p.ux p.ut b n a
  obtain ⟨he,d|d⟩ := p.reduce eq ok
  · exact ⟨s,c,r,i,j,k,_,he,d⟩
  exact ⟨s,c,r,i,k,j,_,he,d⟩

theorem fullSet (cross : G.CrossAt 16 G.One) :
    ∃ s c r i j k, ∃ m ∈ indices, ∃ y < 651, ∃ f g w,
      G.Solo r i ∧ Present G s c r i j k (sheets (fx m) (Fourteen.named y) (ft m)) f g w ∧
      (origin m).map f = L.map w := by
  obtain ⟨s,c,r,i,j,k,m,hm,f,w,p,eq⟩ := fiveFrames cross
  obtain ⟨y,g,hy,h⟩ := p.addY
  exact ⟨s,c,r,i,j,k,m,hm,y,hy,f,g,w,p.solo,h,eq⟩
end Schur.Join.Contact
