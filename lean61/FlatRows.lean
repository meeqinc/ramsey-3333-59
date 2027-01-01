import WeightedFork

/-! When the high end of an edge has degree 15 in its colour, its
neighbourhood splits as 5 + 5 + 4 around the low end.  If no colour at
the low end has degree 16, the two groups of degree 15 can be chosen
to occupy either 5 + 5 or 4 + 5. In the latter case the two other
degrees are forced to be 14, including the original edge colour. -/
namespace Schur.F59
variable {G : F59} {c i j k s r : Nat}

theorem Triple.flipLast (t : G.Triple c i j k) : G.Triple c i k j :=
  ⟨t.cp,t.ip,t.kp,t.jp,t.ik,t.ij,Ne.symm t.jk,
    fun a ap => by rcases t.covers a ap with h|h|h|h <;> simp [h],
    fun f => by rw [t.eq]; omega⟩

abbrev part (G : F59) (s c r i : Nat) := deg G.E (G.N s c) i r

theorem splitAtFifteen (sv : s ∈ G.V) (cp : c ∈ G.P)
    (hc : G.d s c = 15) (rn : r ∈ G.N s c) :
    ∃ i j k, G.Triple c i j k ∧ G.part s c r i = 4 ∧
      G.part s c r j = 5 ∧ G.part s c r k = 5 := by
  obtain ⟨i,j,k,t⟩ := G.takeThree cp
  have g := G.good.neighbors sv c
  have n : (G.N s c).length = 15 := (degree_list G.good c s sv).symm.trans hc
  have each : ∀ x ∈ G.P.erase c, G.part s c r x ≤ 5 :=
    fun _ xp => (Charge.threeDegree g (by rw [List.length_erase_of_mem cp,G.p]) xp rn).1
  have a := each i t.ip
  have b := each j t.jp
  have d := each k t.kp
  have eq : total (G.P.erase c) (G.part s c r) = (G.N s c).length - 1 :=
    sum_degrees g r rn
  rw [t.eq,n] at eq
  by_cases h : G.part s c r i = 4
  · exact ⟨i,j,k,t,h,by omega,by omega⟩
  by_cases h' : G.part s c r j = 4
  · exact ⟨j,k,i,t.rotate,h',by omega,by omega⟩
  exact ⟨k,i,j,t.rotate.rotate,by omega,by omega,by omega⟩

def FiveFlat (G : F59) : Prop :=
  ∃ s ∈ G.V, ∃ c ∈ G.P, G.d s c = 15 ∧ ∃ r ∈ G.N s c,
    ∃ i j k, G.Triple c i j k ∧ G.d r i = 15 ∧ G.d r j = 15 ∧
      G.d r c ≤ 14 ∧ G.part s c r i = 5 ∧ G.part s c r j = 5 ∧ G.part s c r k = 4

def FourFlat (G : F59) : Prop :=
  ∃ s ∈ G.V, ∃ c ∈ G.P, G.d s c = 15 ∧ ∃ r ∈ G.N s c,
    ∃ i j k, G.Triple c i j k ∧ G.d r i = 15 ∧ G.d r j = 15 ∧
      G.d r c = 14 ∧ G.d r k = 14 ∧
      G.part s c r i = 4 ∧ G.part s c r j = 5 ∧ G.part s c r k = 5

theorem CrossAt.flatRows (h : G.CrossAt 15 G.Flat) : G.FiveFlat ∨ G.FourFlat := by
  obtain ⟨s,sv,c,cp,hc,r,rn,lo,m,_⟩ := h
  obtain ⟨i,j,k,t,a,b,d⟩ := splitAtFifteen sv cp hc rn
  have z := G.sum ((nbr_mem G.good).mp rn).1
  rw [total_erase cp,t.eq] at z
  have u := m i (List.mem_of_mem_erase t.ip)
  have v := m j (List.mem_of_mem_erase t.jp)
  have w := m k (List.mem_of_mem_erase t.kp)
  by_cases x : G.d r j = 15
  · by_cases y : G.d r k = 15
    · exact .inl ⟨s,sv,c,cp,hc,r,rn,j,k,i,t.rotate,x,y,lo,b,d,a⟩
    exact .inr ⟨s,sv,c,cp,hc,r,rn,i,j,k,t,by omega,x,by omega,by omega,a,b,d⟩
  exact .inr ⟨s,sv,c,cp,hc,r,rn,i,k,j,t.flipLast,by omega,by omega,by omega,by omega,a,d,b⟩

end Schur.F59

namespace Schur
theorem fromFlatRows (side : OneSideForbidden)
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (grid : ∀ G : F59, ¬G.LocalRows) (narrow : ∀ G : F59, ¬G.NarrowWindow)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) : Bound 4 58 :=
  fromWeighted side m15 m16 nm p x
    (fun G h => h.flatRows.elim (five G) (four G)) grid narrow large weighted
end Schur
