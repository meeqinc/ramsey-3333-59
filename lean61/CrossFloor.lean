import ClanFinal

/-! Only three SAT exclusions are used here. In particular, the
16-to-solo and the 4+5 exclusions are *not* hypotheses. -/
namespace Schur.F59.CrossFloor
variable {G : F59} {s r c : Nat}

structure Laws (G : F59) : Prop where
  noMark : NoMark 59 16
  rich : ¬G.CrossAt 15 G.Rich
  five : ¬G.FiveFlat

def Level (G : F59) (x : Nat) := ∀ i ∈ G.P, 14 ≤ G.d x i

def ShortAt (G : F59) (s r c : Nat) :=
  G.d s c = 15 ∧ ∃ i j k, G.Triple c i j k ∧
    G.d r i = 15 ∧ G.d r j = 15 ∧ G.d r c = 14 ∧ G.d r k = 14 ∧
    G.part s c r i = 4 ∧ G.part s c r j = 5 ∧ G.part s c r k = 5

theorem atLow (p : Laws G) (sv : s ∈ G.V) (cp : c ∈ G.P)
    (hi : G.Meets s c) (rn : r ∈ G.N s c) (lo : G.d r c ≤ 14) :
    G.One r ∨ ShortAt G s r c := by
  have rv := ((nbr_mem G.good).mp rn).1
  by_cases so : G.One r
  · exact .inl so
  have notfull : G.d s c < 16 := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,ip,ic,ai⟩ := G.someOther rv so cp
    obtain ⟨j,jp,ji,aj⟩ := G.someOther rv so ip
    have jc : j ≠ c := by intro e;subst j;unfold Meets at aj;omega
    exact p.noMark G.good G.p G.n s sv c cp (Nat.le_of_not_lt h) r rn
      ⟨i,ip,j,jp,Ne.symm ic,Ne.symm jc,Ne.symm ji,ai,aj⟩
  have hc : G.d s c = 15 := Nat.le_antisymm (by omega) hi
  obtain ⟨m,_⟩ := ((G.threeTypes rv).resolve_left so).resolve_left
    (fun z => p.rich ⟨s,sv,c,cp,hc,r,rn,lo,z⟩)
  obtain ⟨i,j,k,t,a,b,d⟩ := splitAtFifteen sv cp hc rn
  have z := G.sum rv
  rw [total_erase cp,t.eq] at z
  have u := m i (List.mem_of_mem_erase t.ip)
  have v := m j (List.mem_of_mem_erase t.jp)
  have w := m k (List.mem_of_mem_erase t.kp)
  right
  refine ⟨hc,?_⟩
  by_cases x : G.d r j = 15
  · by_cases y : G.d r k = 15
    · exact (p.five ⟨s,sv,c,cp,hc,r,rn,j,k,i,t.rotate,x,y,lo,b,d,a⟩).elim
    exact ⟨i,j,k,t,by omega,x,by omega,by omega,a,b,d⟩
  exact ⟨i,k,j,t.flipLast,by omega,by omega,by omega,by omega,a,d,b⟩

theorem inflow (p : Laws G) (sv : s ∈ G.V) (cp : c ∈ G.P)
    (hi : G.Meets s c) (rn : r ∈ G.N s c) (lo : G.d r c ≤ 14) :
    G.d r c = 14 ∧ Level G r := by
  rcases atLow p sv cp hi rn lo with ⟨i,_,f,v⟩|⟨_,i,j,k,t,x,y,h,z,_⟩
  · have ne : c≠i := by intro e;subst i;omega
    refine ⟨v c cp ne,fun j jp => ?_⟩
    by_cases b : j=i
    · subst j;omega
    exact Nat.le_of_eq (v j jp b).symm
  refine ⟨h,fun l lp => ?_⟩
  rcases t.covers l lp with q|q|q|q <;> subst l <;> omega

theorem floor (p : Laws G) (sv : s ∈ G.V) (cp : c ∈ G.P)
    (hi : G.Meets s c) (rn : r ∈ G.N s c) : 14 ≤ G.d r c := by
  by_cases low : G.d r c ≤ 14
  · exact Nat.le_of_eq (inflow p sv cp hi rn low).1.symm
  omega

theorem opposite (p : Laws G) (rv : r ∈ G.V) (cp : c ∈ G.P)
    (lo : G.d r c ≤ 13) (sn : s ∈ G.N r c) : G.d s c ≤ 14 := by
  have sv := ((nbr_mem G.good).mp sn).1
  apply Classical.byContradiction
  intro high
  have := floor p sv cp (by unfold Meets;omega) (G.rev rv sn)
  omega

theorem unevenNeighbor (p : Laws G) (rv : r ∈ G.V) (cp : c ∈ G.P)
    (lo : G.d r c ≤ 14) (uneven : ¬Level G r) (sn : s ∈ G.N r c) : G.d s c ≤ 14 := by
  have sv := ((nbr_mem G.good).mp sn).1
  apply Classical.byContradiction
  intro high
  exact uneven (inflow p sv cp (by unfold Meets;omega) (G.rev rv sn) lo).2

end Schur.F59.CrossFloor
