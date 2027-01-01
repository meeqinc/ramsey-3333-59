import CountFork

/-! Keep only the hypotheses used in the 16 by 14 local test.
An admissible centre may have to be chosen anew. -/
namespace Schur.F59
open Dense
variable {G : F59}

def WeightedFork (G : F59) : Prop :=
  ∃ c ∈ G.P, ∃ i ∈ G.P, c ≠ i ∧ ∃ r ∈ G.V, G.Solo r c ∧
    (∀ x ∈ G.N r c, G.Meets x c ∧ (G.Solo x c ∨ G.Meets x i)) ∧
    (∀ y ∈ G.N r i, G.Meets y c ∧ (G.Solo y c ∨ G.d y i = 15)) ∧
    FourOrTwo G.E (G.lowSet i) c i r ∧ G.StrongRow c i r

theorem ThinFork.toWeighted (h : G.ThinFork) : G.WeightedFork := by
  obtain ⟨c,i,t,_,n,m,z,zv,sz,_⟩ := h
  have p := List.length_pos_iff_exists_mem.mpr
    ⟨z,G.inLowSet.mpr ⟨zv,Nat.le_of_eq (sz.2 i t.jp (Ne.symm t.ij))⟩⟩
  obtain ⟨r,hr,b,q⟩ := t.strongCentre p n m
  have rv := G.lowSub i hr
  have s := G.lowFork t.either hr
  refine ⟨c,t.ip,i,t.jp,t.ij,r,rv,s,?_,?_,b,q⟩
  · intro x hx
    have xv := ((nbr_mem G.good).mp hx).1
    refine ⟨t.full r rv c t.ip s.1 x hx,?_⟩
    by_cases a : G.Meets x i
    · exact Or.inr a
    exact Or.inl (G.lowFork t.either (G.inLowSet.mpr ⟨xv,by unfold Meets at a;omega⟩))
  intro y hy
  have yv := ((nbr_mem G.good).mp hy).1
  have nf : G.d y i ≠ 16 := by
    intro f
    have a : 15 ≤ G.d r i := t.full y yv i t.jp f r (G.rev rv hy)
    have := s.2 i t.jp (Ne.symm t.ij)
    omega
  rcases t.either y yv with a|a|a
  · exact ⟨show 15 ≤ G.d y c by rw [a.1]; decide,Or.inl a⟩
  · exact (nf a.1).elim
  have b : 15 ≤ G.d y i := a.2
  have := G.cap yv t.jp
  exact ⟨a.1,Or.inr (by omega)⟩

end Schur.F59

namespace Schur
theorem fromWeighted (side : OneSideForbidden)
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (b : ∀ G : F59, ¬G.CrossAt 15 G.Flat)
    (grid : ∀ G : F59, ¬G.LocalRows) (narrow : ∀ G : F59, ¬G.NarrowWindow)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) : Bound 4 58 :=
  fromThin side m15 m16 nm p x b grid narrow large (fun G h => weighted G h.toWeighted)
end Schur
