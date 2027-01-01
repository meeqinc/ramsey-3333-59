import ThreeSolo
/-! Both sides of a 16 by 14 rectangle are high in the 16-colour.
For the fork case choose the incoming colour before choosing the receiver.
The row exclusion here has no hypothesis on the total number of exceptions. -/
namespace Schur.F59
open Reach DoubleHit
variable (G : F59) {i j r : Nat}

def LocalRows : Prop := ∃ i ∈ G.P, G.Common i ∧
    ∃ r ∈ G.V, G.Solo r i ∧ ∃ j ∈ G.P.erase i, ∃ h ∈ G.N r i,
      total ((G.N r i).erase h) (G.exc i) ≤ 4 ∧
      ∀ x ∈ (G.N r i).erase h, deg G.E (G.N r j) i x = 5

theorem noFewNearby (no : ¬G.LocalRows) (ip : i ∈ G.P) (hi : G.Common i)
    (rv : r ∈ G.V) (solo : G.Solo r i) :
    6 ≤ total (G.N r i) (G.exc i) := by
  apply Classical.byContradiction
  intro small
  have few : total (G.N r i) (G.exc i) ≤ 5 := by omega
  obtain ⟨j,jk,amt⟩ := G.longRows ip hi rv solo few
  have jp := List.mem_of_mem_erase jk
  have ji : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jk)
  have sz : (G.N r i).length = 16 := (degree_list G.good i r rv).symm.trans solo.1
  apply no
  refine ⟨i,ip,hi,r,rv,solo,j,jk,dropOneOfSixteen sz ?_ amt ?_ few⟩
  · intro x hx
    have xv := ((nbr_mem G.good).mp hx).1
    have q := Charge.threeDegree (G.good.neighbors xv i)
       (by rw [List.length_erase_of_mem ip,G.p]) jk (G.rev rv hx)
    exact Nat.le_trans (Nat.le_of_eq (Charge.interchange G.good rv xv j i)) q.1
  · intro x hx e
    have xv := ((nbr_mem G.good).mp hx).1
    exact Charge.row G.good G.p ip jp (Ne.symm ji) rv hx (G.zeroExc ip xv e).1

def Window (i j r : Nat) : Prop :=
    (∀ x ∈ G.N r j, G.Meets x j ∧ ¬MarkAt G.E G.V G.P x j) ∧
    (∀ y ∈ G.N r i, G.Meets y j) ∧
    ((G.Common j ∧ 6 ≤ total (G.N r j) (G.exc j)) ∨
      (∀ z ∈ G.V, G.Solo z j ∨ G.Solo z i ∨ (G.Meets z j ∧ G.Meets z i))) ∧
    ∃ L : List Nat, L.Nodup ∧ 3 ≤ L.length ∧ L ⊆ G.N r i ∧
      ∀ s ∈ L, G.d s i = 15 ∧ G.Meets s j ∧
        ∀ x ∈ G.N r j, x ∈ G.N s i → G.Solo x j ∨ G.Meets x i

def ThreeWindows : Prop := ∃ i ∈ G.P, ∃ j ∈ G.P, i ≠ j ∧
    ∃ r ∈ G.V, G.Solo r j ∧ G.Window i j r

theorem makeWindow (full : G.NeighboursHigh) (buf : G.Buffered) (nm : NoMark 59 16)
    (ip : i ∈ G.P) (jp : j ∈ G.P) (ne : i ≠ j) (rv : r ∈ G.V)
    (solo : G.Solo r j) (a : 3 ≤ deg G.E (G.richSet i) i r)
    (either : (G.Common j ∧ 6 ≤ total (G.N r j) (G.exc j)) ∨
      (∀ z ∈ G.V, G.Solo z j ∨ G.Solo z i ∨ (G.Meets z j ∧ G.Meets z i))) :
    G.ThreeWindows := by
  have low := solo.2 i ip ne
  have notFull (s) (sn : s ∈ G.N r i) : G.d s i ≠ 16 := by
    intro e
    have u : 15 ≤ G.d r i := full s ((nbr_mem G.good).mp sn).1 i ip e r (G.rev rv sn)
    omega
  refine ⟨i,ip,j,jp,ne,r,rv,solo,?_,?_,either,?_⟩
  · intro x hx
    exact ⟨full r rv j jp solo.1 x hx,nm G.good G.p G.n r rv j jp (Nat.le_of_eq solo.1.symm) x hx⟩
  · intro y hy
    have yv := ((nbr_mem G.good).mp hy).1
    rcases either with c|b
    · exact c.1 y yv
    rcases b y yv with t|t|t
    · unfold Meets; rw [t.1]; decide
    · exact (notFull y hy t.1).elim
    exact t.1
  · let L := hit G.E i r (G.richSet i)
    have nd : L.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup G.good.vertices)
    have sz : 3 ≤ L.length := by rw [show L.length = _ from hit_len];exact a
    have sub : L ⊆ G.N r i := by
      intro s sl
      obtain ⟨sh,n,c⟩ := mem_hit.mp sl
      exact (nbr_mem G.good).mpr ⟨(G.inRichSet.mp sh).1,Ne.symm n,c⟩
    refine ⟨L,nd,sz,sub,?_⟩
    intro s sl
    obtain ⟨sv,hi⟩ := G.inRichSet.mp (mem_hit.mp sl).1
    have h := notFull s (sub sl)
    have up := G.cap sv ip
    have fifteen : G.d s i = 15 := by unfold Meets at hi;omega
    obtain ⟨jhigh,extra⟩ := G.atFifteen full buf sv ip fifteen (G.rev rv (sub sl)) jp solo
    exact ⟨fifteen,jhigh,fun x hx h => (extra x hx h).2⟩

theorem activeSize (full : G.NeighboursHigh) (ip : i ∈ G.P) (act : G.Active i) :
    16 ≤ (G.richSet i).length := by
  obtain ⟨v,vv,f⟩ := act
  have nd : (G.N v i).Nodup := List.filter_sublist.nodup (G.good.vertices.erase v)
  have sub : G.N v i ⊆ G.richSet i := by
    intro x hx
    exact G.inRichSet.mpr ⟨((nbr_mem G.good).mp hx).1,full v vv i ip f x hx⟩
  have h := nd.length_le_of_subset sub
  have size : (G.N v i).length = 16 := (degree_list G.good i v vv).symm.trans f
  exact Nat.le_trans (Nat.le_of_eq size.symm) h

theorem getWindows (pair : HighPairForbidden) (no : ¬G.LocalRows)
    (full : G.NeighboursHigh) (buf : G.Buffered) (nm : NoMark 59 16) :
    G.ThreeWindows := by
  rcases G.commonOrFork full buf nm with ⟨j,jp,common⟩|fork
  · rcases G.alternative18 pair with ⟨c,cp,h,_,e⟩|⟨i,ip,r,rl,⟨k,_,solo⟩,a⟩|b
    · exact (no ⟨c,cp,h,e⟩).elim
    · obtain ⟨rv,low⟩ := G.inLowSet.mp rl
      have hj : 15 ≤ G.d r j := common r rv
      have eq : j = k := by
        apply Classical.byContradiction
        intro bad
        have := solo.2 j jp bad
        omega
      subst k
      have ne : i ≠ j := by intro e;subst i;omega
      exact G.makeWindow full buf nm ip jp ne rv solo a
        (Or.inl ⟨common,G.noFewNearby no jp common rv solo⟩)
    exact (b buf).elim
  obtain ⟨j,jp,i,ip,ji,_,ai,split,⟨v,vv,sv⟩,_⟩ := fork
  have n : ¬G.Common i := by
    intro c
    have h : 15 ≤ G.d v i := c v vv
    have := sv.2 i ip (Ne.symm ji)
    omega
  have size := G.activeSize full ip ai
  have splitSize := G.sizeSplit i
  have pos := G.lowPos n
  obtain ⟨r,rl,a⟩ := G.tripleTen ip (by omega) (by omega)
  obtain ⟨rv,lo⟩ := G.inLowSet.mp rl
  rcases split r rv with t|t|t
  · exact G.makeWindow full buf nm ip jp (Ne.symm ji) rv t a (Or.inr split)
  · have := t.1;omega
  have h : 15 ≤ G.d r i := t.2
  omega

theorem fullOfOnly (nm : NoMark 59 16) (p : ¬G.CrossAt 16 G.One) :
    G.NeighboursHigh := by
  intro s sv i ip f r rn
  have rv := ((nbr_mem G.good).mp rn).1
  apply Classical.byContradiction
  intro no
  have lo : G.d r i ≤ 14 := by unfold Meets at no;omega
  have b : ¬G.One r := fun w => p ⟨s,sv,i,ip,f,r,rn,lo,w⟩
  obtain ⟨j,jp,ji,hj⟩ := G.someOther rv b ip
  obtain ⟨k,kp,kj,hk⟩ := G.someOther rv b jp
  have ik : i ≠ k := by intro e;subst k;exact no hk
  exact nm G.good G.p G.n s sv i ip (Nat.le_of_eq f.symm) r rn
    ⟨j,jp,k,kp,Ne.symm ji,ik,Ne.symm kj,hj,hk⟩
end Schur.F59

namespace Schur
theorem fromWindows (pair : HighPairForbidden) (nm : NoMark 59 16)
    (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (b : ∀ G : F59, ¬G.CrossAt 15 G.Flat)
    (grid : ∀ G : F59, ¬G.LocalRows)
    (t : ∀ G : F59, G.NeighboursHigh → G.Buffered → ¬G.ThreeWindows) : Bound 4 58 := by
  have bad (G : F59) : False := by
    have f := G.fullOfOnly nm (p G)
    have u := G.bufferedOfCuts f (x G) (b G)
    exact t G f u (G.getWindows pair (grid G) f u nm)
  intro E V P g hp
  exact fromThreshold59 pair (fun G _ => bad G) (fun G _ => bad G) g hp
end Schur
