import NarrowRows

/-! A single 15-row test covers both uses of the common-colour
rectangle, even before we know any lower bound on the opposite colour
at the columns. The 14-long-row test is unchanged. -/
namespace Schur.F59
open Charge
variable {G : F59}

def WideOne (G : F59) : Prop :=
  ∃ c ∈ G.P, ∃ i ∈ G.P.erase c, ∃ r ∈ G.V, G.Solo r c ∧
    (∀ x ∈ G.N r c, G.Meets x c ∧ (G.width c i r x = 4 ∨ G.width c i r x = 5)) ∧
    (∀ y ∈ G.N r i, G.Meets y c) ∧
    (∃ h ∈ G.N r c, ∀ x ∈ (G.N r c).erase h, G.width c i r x = 5) ∧
    ∃ e : Nat → Nat, total (G.N r c) e ≤ 7 ∧
      ∀ x ∈ G.N r c, e x = 0 → G.width c i r x = 5 ∧ G.OtherFourteen c x

theorem OneGap.wide (a : G.OneGap) : G.WideOne := by
  obtain ⟨c,i,r,b,rest⟩ := a
  exact ⟨c,b.cp,i,b.ip,r,b.rv,b.solo,b.rows,fun y hy => (b.cols y hy).1,rest⟩

theorem LocalRows.wide (a : G.LocalRows) : G.WideOne := by
  obtain ⟨c,cp,common,r,rv,s,i,ip,h,hh,few,long⟩ := a
  refine ⟨c,cp,i,ip,r,rv,s,?_,fun y hy => common y ((nbr_mem G.good).mp hy).1,
    ⟨h,hh,long⟩,G.exc c,?_,?_⟩
  · intro x hx
    have z := common x ((nbr_mem G.good).mp hx).1
    have u := oppositeDegree rv cp ip hx
    have t : 15 ≤ G.d x c := z
    exact ⟨z,by omega⟩
  · rw [total_erase hh]
    have := G.excLe c h
    omega
  intro x hx e
  have t := G.zeroExc cp ((nbr_mem G.good).mp hx).1 e
  have u := oppositeDegree rv cp ip hx
  have tr := t.1
  refine ⟨by omega,?_⟩
  intro j jp
  have ne : j ≠ c := fun a => G.good.colors.not_mem_erase (a ▸ jp)
  exact Nat.le_of_eq (t.2 j (List.mem_of_mem_erase jp) ne).symm
end Schur.F59

namespace Schur
theorem fromWideOne (side : OneSideForbidden)
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.TwoGaps)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) : Bound 4 58 :=
  fromNarrowRows side m15 m16 nm p x five four
    (fun G t => one G t.wide) (fun G t => one G t.wide) two large weighted
end Schur
