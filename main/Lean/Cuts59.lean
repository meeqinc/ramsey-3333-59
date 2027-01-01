import Charge

/-! Six types of threshold crossings on 59 vertices. The source degree
is 15 or 16. The receiver either has a unique high colour, has a full
colour and a second high colour, or has two colours of degree 15 and
no full colour. A degree-16 source can be excluded before imposing
any extra condition on the colours of its neighbours. -/
namespace Schur
namespace F59
variable (G : F59)
def One (v : Nat) : Prop := ∃ j ∈ G.P, G.Solo v j
def Rich (v : Nat) : Prop := ∃ j ∈ G.P, G.d v j = 16 ∧
    ∃ k ∈ G.P, k ≠ j ∧ G.Meets v k
def Flat (v : Nat) : Prop := (∀ c ∈ G.P, G.d v c ≤ 15) ∧
    ∃ j ∈ G.P, G.d v j = 15 ∧ ∃ k ∈ G.P, k ≠ j ∧ G.d v k = 15
def CrossAt (d : Nat) (pred : Nat → Prop) : Prop :=
  ∃ s ∈ G.V, ∃ i ∈ G.P, G.d s i = d ∧ ∃ r ∈ G.N s i, G.d r i ≤ 14 ∧ pred r
def NeighboursHigh : Prop :=
  ∀ s ∈ G.V, ∀ i ∈ G.P, G.d s i = 16 → ∀ r ∈ G.N s i, G.Meets r i

theorem someOther {v} (vv : v ∈ G.V) (notOne : ¬G.One v) {i} (ip : i ∈ G.P) :
    ∃ j ∈ G.P, j ≠ i ∧ G.Meets v j := by
  apply Classical.byContradiction
  intro h
  exact notOne ⟨i,ip,G.oneHigh vv ip (fun j jp ji a => h ⟨j,jp,ji,a⟩)⟩

theorem threeTypes {v} (vv : v ∈ G.V) : G.One v ∨ G.Rich v ∨ G.Flat v := by
  by_cases only : G.One v
  · exact Or.inl only
  right
  by_cases full : ∃ i ∈ G.P, G.d v i = 16
  · obtain ⟨i,ip,e⟩ := full
    exact Or.inl ⟨i,ip,e,G.someOther vv only ip⟩
  have h : ∀ c ∈ G.P, G.d v c ≤ 15 := by
    intro c cp
    have := G.cap vv cp
    have : G.d v c ≠ 16 := fun e => full ⟨c,cp,e⟩
    omega
  obtain ⟨i,ip,hi⟩ := G.findHigh vv
  obtain ⟨j,jp,ji,hj⟩ := G.someOther vv only ip
  exact Or.inr ⟨h,i,ip,Nat.le_antisymm (h i ip) hi,j,jp,ji,Nat.le_antisymm (h j jp) hj⟩

theorem typesDeny {d : Nat} (o : ¬G.CrossAt d G.One)
    (r : ¬G.CrossAt d G.Rich) (b : ¬G.CrossAt d G.Flat) {s i v}
    (sv : s ∈ G.V) (ip : i ∈ G.P) (eq : G.d s i = d) (vn : v ∈ G.N s i) :
    G.Meets v i := by
  apply Classical.byContradiction
  intro bad
  have lo : G.d v i ≤ 14 := by unfold Meets at bad; omega
  rcases G.threeTypes ((nbr_mem G.good).mp vn).1 with a|a|a
  · exact o ⟨s,sv,i,ip,eq,v,vn,lo,a⟩
  · exact r ⟨s,sv,i,ip,eq,v,vn,lo,a⟩
  · exact b ⟨s,sv,i,ip,eq,v,vn,lo,a⟩

theorem firstThree (o : ¬G.CrossAt 16 G.One) (r : ¬G.CrossAt 16 G.Rich)
    (b : ¬G.CrossAt 16 G.Flat) : G.NeighboursHigh :=
  fun _ sv _ ip eq _ vn => G.typesDeny o r b sv ip eq vn

theorem lastThree (high : G.NeighboursHigh)
    (o : ¬G.CrossAt 15 G.One) (r : ¬G.CrossAt 15 G.Rich)
    (b : ¬G.CrossAt 15 G.Flat) : ¬G.Crossing := by
  rintro ⟨i,ip,s,sv,h,v,vn,lo⟩
  have upper := G.cap sv ip
  unfold Meets at h
  by_cases eq : G.d s i = 16
  · have : 15 ≤ G.d v i := high s sv i ip eq v vn
    omega
  have : 15 ≤ G.d v i := G.typesDeny o r b sv ip (by omega) vn
  omega

end F59

theorem sixCuts (h : HighPairForbidden) (test : Charge.Grid14)
    (s : ∀ G : F59, ¬G.CrossAt 16 G.Rich)
    (e : ∀ G : F59, ¬G.CrossAt 16 G.Flat)
    (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, G.NeighboursHigh → ¬G.CrossAt 15 G.Rich)
    (b : ∀ G : F59, G.NeighboursHigh → ¬G.CrossAt 15 G.Flat)
    (q : ∀ G : F59, G.NeighboursHigh → ¬G.CrossAt 15 G.One) : Bound 4 58 := by
  apply Charge.crossingOnly test h
  intro G
  have a := G.firstThree (p G) (s G) (e G)
  exact G.lastThree a (q G a) (x G a) (b G a)
end Schur
