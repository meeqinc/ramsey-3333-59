import SevenEnd

/-! In the common colour case a solo centre can be chosen with no
exceptions to the degree-14 condition on the rows of the 78-case.
All three opposite rectangles at this centre have the same count. -/
namespace Schur.F59
variable {G : F59} {c i r : Nat}

def ExactTwo (G : F59) : Prop :=
  ∃ c i r, G.HighBox c i r ∧
    (∃ h ∈ G.N r c, ∃ k ∈ (G.N r c).erase h,
      G.width c i r h = 4 ∧ G.width c i r k = 4 ∧
      ∀ x ∈ ((G.N r c).erase h).erase k, G.width c i r x = 5) ∧
    ∀ x ∈ G.N r c, G.OtherFourteen c x

theorem ExactTwo.toTwoGaps (a : G.ExactTwo) : G.TwoGaps := by
  obtain ⟨c,i,r,b,s,d⟩ := a
  exact ⟨c,i,r,b,s,fun _ => 0,by simp,fun x h _ => d x h⟩

theorem CommonPattern.balanced (h : G.CommonPattern c) (rv : r ∈ G.V)
    (s : G.Solo r c) (few : total (G.N r c) (G.exc c) ≤ 6) (one : ¬G.WideOne) :
    total (G.N r c) (G.exc c) = 6 ∧
    (∀ x ∈ G.N r c, G.fullException c x = 0 ∧ G.OtherFourteen c x) ∧
    (∀ i ∈ G.P.erase c, G.acrossI c i r = 78) := by
  have size : (G.P.erase c).length = 3 := by rw [List.length_erase_of_mem h.cp,G.p]
  have e := G.exactRectangleSum h rv s
  have top (i) (ip : i ∈ G.P.erase c) : G.acrossI c i r ≤ 78 := by
    apply Nat.le_of_not_gt
    intro a
    have b := h.box rv s ip
    have sz : (G.N r c).length = 16 := (degree_list G.good c r rv).symm.trans s.1
    have ok := fun x hx => (b.rows x hx).2
    apply one
    apply OneGap.wide
    refine ⟨c,i,r,b,RowCounts.one sz ok a,G.exc c,by omega,?_⟩
    intro x hx eq
    have xv := ((nbr_mem G.good).mp hx).1
    have solo := G.zeroExc h.cp xv eq
    have q := (oppositeDegree rv h.cp ip hx).2
    have p := (oppositeDegree rv h.cp ip hx).1
    refine ⟨by have := solo.1;omega,?_⟩
    intro j jp
    have ne : j ≠ c := fun a => G.good.colors.not_mem_erase (a ▸ jp)
    exact Nat.le_of_eq (solo.2 j (List.mem_of_mem_erase jp) ne).symm
  have cap := total_le (L:=G.P.erase c) (f:=fun i => G.acrossI c i r)
    (g:=fun _ => 78) top
  rw [total_const,size] at cap
  refine ⟨by omega,?_,?_⟩
  · intro x hx
    have a := total_erase hx (G.fullException c)
    have z : G.fullException c x = 0 := by omega
    exact ⟨z,fun _ jp => (h.lowDegrees ((nbr_mem G.good).mp hx).1 jp).2 z⟩
  intro i ip
  have q := total_le (L:=(G.P.erase c).erase i) (f:=fun j => G.acrossI c j r)
    (g:=fun _ => 78) (fun _ a => top _ (List.mem_of_mem_erase a))
  rw [total_const,List.length_erase_of_mem ip,size] at q
  rw [total_erase ip] at e
  have := top i ip
  omega

theorem regularExact (G : F59) (mixed : MixedSideForbidden 15)
    (buf : G.Buffered) (one : ¬G.WideOne) (reg : G.RegularCommon) : G.ExactTwo := by
  obtain ⟨c,cp,hi,no,off,i,_,j,jp,_,u,uv,q,_⟩ := reg
  have hc : G.CommonPattern c := ⟨cp,hi,no,off⟩
  obtain ⟨r,rv,s,le⟩ := hc.smallSix buf mixed ⟨u,uv,G.monoInCommon cp hi uv ⟨j,jp,q⟩⟩
  rw [← G.touchEx rv] at le
  obtain ⟨_,all,eq⟩ := hc.balanced rv s le one
  have size : (G.P.erase c).length = 3 := by rw [List.length_erase_of_mem cp,G.p]
  obtain ⟨k,kp⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (G.P.erase c).length)
  have b := hc.box rv s kp
  have sz : (G.N r c).length = 16 := (degree_list G.good c r rv).symm.trans s.1
  exact ⟨c,k,r,b,RowCounts.two sz (fun _ h => (b.rows _ h).2) (eq k kp),fun _ h => (all _ h).2⟩
end Schur.F59

namespace Schur
theorem fromExactTwo (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) :
    Bound 4 58 := by
  have side : OneSideForbidden := mixedImpliesSide m15 m16
  have grid : ∀ G : F59, ¬G.LocalRows := fun G t => one G t.wide
  have b : ∀ G : F59, ¬G.CrossAt 15 G.Flat :=
    fun G t => t.flatRows.elim (five G) (four G)
  have bad (G : F59) : False := by
    have full := G.fullOfOnly nm (p G)
    have buf := G.bufferedOfCuts full (x G) (b G)
    rcases G.commonOrFork full buf nm with ⟨c,cp,h⟩|f
    · have a : G.ClearCommon :=
        ⟨c,cp,h,G.commonNoMark nm buf cp h (grid G) side,G.getWindows side.large (grid G) full buf nm⟩
      exact two G (G.regularExact m15 buf (one G) (G.regularCommon m16 full buf a))
    exact (G.twoForks side nm full buf f).elim (large G) (fun h => weighted G h.toWeighted)
  intro E V P g hp
  exact fromThreshold59 side.large (fun G _ => bad G) (fun G _ => bad G) g hp
end Schur
