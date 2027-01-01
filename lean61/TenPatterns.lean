import CrossFloor

/-! The local ten-test statement before taking orbits. The remaining
edge types can also be forced at specific vertices of a fixed graph
under the other eight tests. No solver logs enter these implications. -/
namespace Schur.F59.CrossFloor
variable {G : F59}

theorem split (p : Laws G) (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (P : ¬G.CrossAt 16 G.One) (Q : ¬G.FourFlat) :
    ((∃ c ∈ G.P, G.Common c) ∧ (G.WideOne ∨ G.ExactTwo)) ∨
      (G.Fork ∧ G.WeightedFork) := by
  have side : OneSideForbidden := mixedImpliesSide m15 m16
  have full := G.fullOfOnly p.noMark P
  have buf := G.bufferedOfCuts full p.rich (fun h => h.flatRows.elim p.five Q)
  rcases G.commonOrFork full buf p.noMark with ⟨c,cp,h⟩|f
  · left
    refine ⟨⟨c,cp,h⟩,?_⟩
    by_cases one : G.WideOne
    · exact .inl one
    have grid : ¬ G.LocalRows := fun h => one h.wide
    have k : G.ClearCommon :=
      ⟨c,cp,h,G.commonNoMark p.noMark buf cp h grid side,
       G.getWindows side.large grid full buf p.noMark⟩
    exact .inr (G.regularExact m15 buf one (G.regularCommon m16 full buf k))
  exact .inr ⟨f,(G.twoForks side p.noMark full buf f).elim HeavyFork.weighted ThinFork.toWeighted⟩

structure EightChecks (G : F59) extends Laws G where
  m15 : MixedSideForbidden 15
  m16 : MixedSideForbidden 16
  one : ¬G.WideOne
  two : ¬G.ExactTwo
  weight : ¬G.WeightedFork

theorem residual (e : EightChecks G) : G.CrossAt 16 G.One ∨ G.FourFlat := by
  by_cases P : G.CrossAt 16 G.One
  · exact .inl P
  right
  apply Classical.byContradiction
  intro Q
  rcases split e.toLaws e.m15 e.m16 P Q with ⟨_,h⟩|⟨_,h⟩
  · exact h.elim e.one e.two
  exact e.weight h

theorem forcedEdge (e : EightChecks G) :
    ∃ s ∈ G.V, ∃ c ∈ G.P, ∃ r ∈ G.N s c, G.d r c = 14 ∧ Level G r ∧
      ((G.d s c = 16 ∧ G.One r) ∨ ShortAt G s r c) := by
  rcases residual e with ⟨s,sv,c,cp,eq,r,rn,lo,a⟩|⟨s,sv,c,cp,eq,r,rn,i,j,k,t,b,d,u,v,g⟩
  · have h : G.Meets s c := by unfold Meets;omega
    have p := inflow e.toLaws sv cp h rn lo
    exact ⟨s,sv,c,cp,r,rn,p.1,p.2,.inl ⟨eq,a⟩⟩
  have p := inflow e.toLaws sv cp (Nat.le_of_eq eq.symm) rn (Nat.le_of_eq u)
  exact ⟨s,sv,c,cp,r,rn,u,p.2,.inr ⟨eq,i,j,k,t,b,d,u,v,g⟩⟩

theorem afterFull (e : EightChecks G) (P : ¬G.CrossAt 16 G.One) :
    G.NeighboursHigh ∧ G.FourFlat :=
  ⟨G.fullOfOnly e.noMark P,(residual e).resolve_left P⟩

end Schur.F59.CrossFloor

namespace Schur
open F59.CrossFloor

theorem boundFrom59 (bad : F59 → False) : Bound 4 58 := by
  intro E L C g hp
  by_cases ok : L.length ≤ 58
  · exact ok
  let V := L.take 59
  have size : V.length = 59 := by simp only [V,List.length_take]; omega
  have sub : ∀ z ∈ V, z ∈ L := fun _ hz => List.mem_of_mem_take hz
  have v : Good E V C :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  exact False.elim (bad ⟨E,V,C,v,size,hp⟩)

theorem fromTenLocal (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (P : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (X : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (weight : ∀ G : F59, ¬G.WeightedFork) : Bound 4 58 := by
  apply boundFrom59
  intro G
  have e : EightChecks G := ⟨⟨nm,X G,five G⟩,m15,m16,one G,two G,weight G⟩
  exact (residual e).elim (P G) (four G)

end Schur
