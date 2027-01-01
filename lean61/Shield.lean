import ShortRow

/-!
If full sources cannot cross, and other sources can cross only at
vertices with a unique high colour, all vertices with two high colours
share *each* colour which is full somewhere. This restricts the 15 cut
at a unique high receiver without assuming any global regularity.
-/
namespace Schur.F59
variable (G : F59) {r v s x i j k : Nat}

def Buffered : Prop := ∀ s ∈ G.V, ∀ i ∈ G.P, G.Meets s i →
    ∀ r ∈ G.N s i, ¬G.One r → G.Meets r i
def Active (i : Nat) : Prop := ∃ v ∈ G.V, G.d v i = 16

theorem bufferedOfCuts (full : G.NeighboursHigh)
    (xr : ¬G.CrossAt 15 G.Rich) (xb : ¬G.CrossAt 15 G.Flat) : G.Buffered := by
  intro s sv i ip hi r rn b
  by_cases a : G.d s i = 16
  · exact full s sv i ip a r rn
  have t := G.cap sv ip
  have e : G.d s i = 15 := by unfold Meets at hi;omega
  apply Classical.byContradiction
  intro low
  have lo : G.d r i ≤ 14 := by unfold Meets at low;omega
  rcases G.threeTypes ((nbr_mem G.good).mp rn).1 with h|h|h
  · exact b h
  · exact xr ⟨s,sv,i,ip,e,r,rn,lo,h⟩
  exact xb ⟨s,sv,i,ip,e,r,rn,lo,h⟩

theorem bReceives (full : G.NeighboursHigh) (buf : G.Buffered)
    (ip : i ∈ G.P) (active : G.Active i) (rv : r ∈ G.V) (b : ¬G.One r) : G.Meets r i := by
  obtain ⟨v,vv,h⟩ := active
  by_cases rn : r ∈ G.N v i
  · exact full v vv i ip h r rn
  obtain ⟨x,hx,c⟩ := saturation G.good G.p vv ip rv h rn
  have ne : r ≠ x := fun w => rn (w.symm ▸ hx)
  exact buf x ((nbr_mem G.good).mp hx).1 i ip (full v vv i ip h x hx)
    r ((nbr_mem G.good).mpr ⟨rv,ne,c⟩) b

theorem notOne15 (ip : i ∈ G.P) (e : G.d s i = 15) : ¬G.One s := by
  rintro ⟨j,_,m,n⟩
  by_cases h : i = j
  · subst j;omega
  have := n i ip h
  omega

/-- The 15-source has a second high colour, namely the receiver's
unique high colour. Every common point of the two displayed groups
has the receiver's high colour; it is either solo or high in both. -/
theorem atFifteen (full : G.NeighboursHigh) (buf : G.Buffered)
    (sv : s ∈ G.V) (ip : i ∈ G.P) (e : G.d s i = 15) (rn : r ∈ G.N s i)
    (jp : j ∈ G.P) (solo : G.Solo r j) :
    G.Meets s j ∧ ∀ x ∈ G.N r j, x ∈ G.N s i →
      G.Meets x j ∧ (G.Solo x j ∨ G.Meets x i) := by
  have rv := ((nbr_mem G.good).mp rn).1
  refine ⟨G.bReceives full buf jp ⟨r,rv,solo.1⟩ sv (G.notOne15 ip e),?_⟩
  intro x xr xs
  have hj := full r rv j jp solo.1 x xr
  refine ⟨hj,?_⟩
  by_cases b : G.One x
  · obtain ⟨k,kp,sk⟩ := b
    by_cases eq : j = k
    · subst k;exact Or.inl sk
    have z := sk.2 j jp eq
    unfold Meets at hj
    omega
  exact Or.inr (buf s sv i ip (by unfold Meets;omega) x xs b)

/-- If the incoming colour itself is full anywhere then each low
vertex has an incoming edge from a 15-vertex adjacent to that full
vertex. The full vertex can be prescribed in advance. -/
theorem activeArrival (full : G.NeighboursHigh) (buf : G.Buffered)
    (ip : i ∈ G.P) (vv : v ∈ G.V) (fv : G.d v i = 16)
    (rv : r ∈ G.V) (lo : G.d r i ≤ 14) :
    ∃ s ∈ G.N v i, r ∈ G.N s i ∧ G.d s i = 15 ∧
      ∃ j ∈ G.P, j ≠ i ∧ G.Solo r j ∧ G.Meets s j := by
  have rn : r ∉ G.N v i := by
    intro h
    have t : 15 ≤ G.d r i := full v vv i ip fv r h
    omega
  obtain ⟨s,sn,c⟩ := saturation G.good G.p vv ip rv fv rn
  have sv := ((nbr_mem G.good).mp sn).1
  have edge : r ∈ G.N s i := (nbr_mem G.good).mpr ⟨rv,fun w => rn (w.symm ▸ sn),c⟩
  have high := full v vv i ip fv s sn
  have e : G.d s i = 15 := by
    have n : G.d s i ≠ 16 := by
      intro f
      have t : 15 ≤ G.d r i := full s sv i ip f r edge
      omega
    have := G.cap sv ip
    unfold Meets at high
    omega
  have one : G.One r := by
    apply Classical.byContradiction
    intro b
    have t : 15 ≤ G.d r i := buf s sv i ip high r edge b
    omega
  obtain ⟨j,jp,a⟩ := one
  refine ⟨s,sn,edge,e,j,jp,?_,a,(G.atFifteen full buf sv ip e edge jp a).1⟩
  intro eq
  have t := a.1
  subst j
  omega

def Shared15 : Prop := ∃ s ∈ G.V, ∃ i ∈ G.P, G.d s i = 15 ∧
    ∃ r ∈ G.N s i, ∃ j ∈ G.P, j ≠ i ∧ G.Solo r j ∧ G.Meets s j ∧
      ∀ x ∈ G.N r j, x ∈ G.N s i → G.Meets x j ∧ (G.Solo x j ∨ G.Meets x i)

theorem sharedOfCross (full : G.NeighboursHigh) (buf : G.Buffered) (cross : G.Crossing) :
    G.Shared15 := by
  obtain ⟨i,ip,s,sv,hs,r,rn,lo⟩ := cross
  have e : G.d s i = 15 := by
    have n : G.d s i ≠ 16 := by
      intro f
      have t : 15 ≤ G.d r i := full s sv i ip f r rn
      omega
    have := G.cap sv ip
    unfold Meets at hs
    omega
  have one : G.One r := by
    apply Classical.byContradiction
    intro b
    have t : 15 ≤ G.d r i := buf s sv i ip hs r rn b
    omega
  obtain ⟨j,jp,a⟩ := one
  refine ⟨s,sv,i,ip,e,r,rn,j,jp,?_,a,G.atFifteen full buf sv ip e rn jp a⟩
  intro eq
  have t := a.1
  subst j
  omega
end Schur.F59

namespace Schur.F59
variable (G : F59) {i j k : Nat}

theorem soloWhenThree (full : G.NeighboursHigh) (buf : G.Buffered)
    (nm : NoMark 59 16) (ip : i ∈ G.P) (jp : j ∈ G.P) (kp : k ∈ G.P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (aj : G.Active j) (ak : G.Active k)
    {v : Nat} (vv : v ∈ G.V) (fv : G.d v i = 16) :
    ∀ x ∈ G.N v i, G.Solo x i := by
  intro x hx
  have xv := ((nbr_mem G.good).mp hx).1
  have hi := full v vv i ip fv x hx
  have h : G.One x := by
    apply Classical.byContradiction
    intro b
    exact nm G.good G.p G.n v vv i ip (Nat.le_of_eq fv.symm) x hx
      ⟨j,jp,k,kp,ij,ik,jk,G.bReceives full buf jp aj xv b,G.bReceives full buf kp ak xv b⟩
  obtain ⟨u,_,a⟩ := h
  by_cases e : i = u
  · subst u;exact a
  have := a.2 i ip e
  unfold Meets at hi
  omega

def sixteens (i v : Nat) := if G.d v i = 16 then 1 else 0

theorem countWhenThree (full : G.NeighboursHigh) (buf : G.Buffered)
    (nm : NoMark 59 16) (ip : i ∈ G.P) (jp : j ∈ G.P) (kp : k ∈ G.P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ai : G.Active i) (aj : G.Active j) (ak : G.Active k) :
    32 ≤ total G.V (G.sixteens i) := by
  obtain ⟨v,vv,fv⟩ := ai
  have only := fun {z} (zv : z ∈ G.V) (f : G.d z i = 16) =>
    G.soloWhenThree full buf nm ip jp kp ij ik jk aj ak zv f
  obtain ⟨x,hx⟩ := G.pick vv (i:=i) (by omega)
  have xv := ((nbr_mem G.good).mp hx).1
  have fx := (only vv fv x hx).1
  have b := G.edgeBound (f:=G.sixteens i) vv hx
    (fun y hy => by simp [sixteens,(only vv fv y hy).1])
    (fun y hy => by simp [sixteens,(only xv fx y hy).1])
  omega

/-- The two counts are made separately and are disjoint: the
neighbours counted above are solo, even if another vertex were double. -/
theorem noThreeActive (full : G.NeighboursHigh) (buf : G.Buffered)
    (nm : NoMark 59 16) (ip : i ∈ G.P) (jp : j ∈ G.P) (kp : k ∈ G.P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ai : G.Active i) (aj : G.Active j) (ak : G.Active k) : False := by
  have a := G.countWhenThree full buf nm ip jp kp ij ik jk ai aj ak
  have b := G.countWhenThree full buf nm jp ip kp (Ne.symm ij) jk ik aj ai ak
  have dis : total G.V (fun v => G.sixteens i v + G.sixteens j v) ≤ total G.V (fun _ => 1) := by
    apply total_le
    intro v vv
    have ne : G.d v i = 16 → G.d v j = 16 → False := by
      intro fi fj
      obtain ⟨x,hx⟩ := G.pick vv (i:=i) (by omega)
      have xv := ((nbr_mem G.good).mp hx).1
      have fx := (G.soloWhenThree full buf nm ip jp kp ij ik jk aj ak vv fi x hx).1
      have si := G.soloWhenThree full buf nm ip jp kp ij ik jk aj ak xv fx v (G.rev vv hx)
      have := si.2 j jp (Ne.symm ij)
      omega
    unfold sixteens
    split
    · rename_i fi
      rw [ite_eq_right (ne fi)]
      decide
    split <;> omega
  rw [total_add,total_const,G.n] at dis
  omega

theorem existsActive (buf : G.Buffered) :
    ∃ i ∈ G.P, G.Active i := by
  apply Classical.byContradiction
  intro none
  have b : ∀ r ∈ G.V, ¬G.One r := by
    rintro r rv ⟨i,ip,h⟩
    exact none ⟨i,ip,r,rv,h.1⟩
  obtain ⟨v,vv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < G.V.length by rw [G.n];decide)
  obtain ⟨i,ip,mi⟩ := G.findHigh vv
  have c : ClosedHigh G.E G.V i := fun s sv hs r rn =>
    buf s sv i ip hs r rn (b r ((nbr_mem G.good).mp rn).1)
  exact none ⟨i,ip,G.fullSome ip
    (closedUniform G.good G.p (by rw [G.n];decide) ip c vv mi)⟩

theorem twoActiveOfNoncommon (full : G.NeighboursHigh) (buf : G.Buffered)
    (ip : i ∈ G.P) (a : G.Active i) (nc : ¬G.Common i) :
    ∃ j ∈ G.P, i ≠ j ∧ ∃ v ∈ G.V, G.Solo v j := by
  apply Classical.byContradiction
  intro bad
  apply nc
  intro v vv
  by_cases b : G.One v
  · obtain ⟨j,jp,h⟩ := b
    by_cases e : i = j
    · subst j;unfold Meets;rw [h.1];decide
    exact (bad ⟨j,jp,e,v,vv,h⟩).elim
  exact G.bReceives full buf ip a vv b

def Fork : Prop := ∃ i ∈ G.P, ∃ j ∈ G.P, i ≠ j ∧ G.Active i ∧ G.Active j ∧
    (∀ v ∈ G.V, G.Solo v i ∨ G.Solo v j ∨ (G.Meets v i ∧ G.Meets v j)) ∧
    (∃ r ∈ G.V, G.Solo r i) ∧ (∃ s ∈ G.V, G.Solo s j)

theorem commonOrFork (full : G.NeighboursHigh) (buf : G.Buffered) (nm : NoMark 59 16) :
    (∃ i ∈ G.P, G.Common i) ∨ G.Fork := by
  by_cases yes : ∃ i ∈ G.P, G.Common i
  · exact Or.inl yes
  obtain ⟨i,ip,ai⟩ := G.existsActive buf
  obtain ⟨j,jp,ij,v,vv,h⟩ := G.twoActiveOfNoncommon full buf ip ai (fun c => yes ⟨i,ip,c⟩)
  have aj : G.Active j := ⟨v,vv,h.1⟩
  have either : ∀ k ∈ G.P, G.Active k → i = k ∨ j = k := by
    intro k kp ak
    by_cases e : i = k
    · exact Or.inl e
    exact Or.inr (Classical.byContradiction (fun ne =>
      G.noThreeActive full buf nm ip jp kp ij e ne ai aj ak))
  obtain ⟨k,kp,jk,r,rv,g⟩ := G.twoActiveOfNoncommon full buf jp aj (fun c => yes ⟨j,jp,c⟩)
  have ik : i = k := (either k kp ⟨r,rv,g.1⟩).resolve_right jk
  refine Or.inr ⟨i,ip,j,jp,ij,ai,aj,?_,⟨r,rv,ik.symm ▸ g⟩,v,vv,h⟩
  intro x xv
  by_cases b : G.One x
  · obtain ⟨u,up,t⟩ := b
    rcases either u up ⟨x,xv,t.1⟩ with e|e
    · subst u;exact Or.inl t
    subst u;exact Or.inr (Or.inl t)
  exact Or.inr (Or.inr ⟨G.bReceives full buf ip ai xv b,G.bReceives full buf jp aj xv b⟩)
end Schur.F59

namespace Schur
theorem fromShared15 (pair : HighPairForbidden) (test : Charge.Grid14)
    (s : ∀ G : F59, ¬G.CrossAt 16 G.Rich) (e : ∀ G : F59, ¬G.CrossAt 16 G.Flat)
    (p16 : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (b : ∀ G : F59, ¬G.CrossAt 15 G.Flat)
    (shared : ∀ G : F59, ¬G.Shared15) : Bound 4 58 := by
  intro E V P g hp
  refine fromThreshold59 pair ?_ (Charge.noAllSolo test) g hp
  intro G cross
  have high := G.firstThree (p16 G) (s G) (e G)
  exact shared G (G.sharedOfCross high (G.bufferedOfCuts high (x G) (b G)) cross)
end Schur
