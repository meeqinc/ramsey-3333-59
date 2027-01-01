import SmallChoice
import EightEnd

/-! The 59-vertex bound with two explicit tests for the fork case.
One asks about many marked vertices in two high neighbourhoods.
The other asks about a 16 by 14 rectangle at a solo vertex. -/
namespace Schur.F59
open TwoAcross Dense
variable {G : F59} {c i : Nat}

def HeavyFork (G : F59) : Prop :=
  ∃ c i, G.Sides c i ∧ ∃ k ∈ G.P, c ≠ k ∧ i ≠ k ∧
    Clean G.E (G.lowSet i) k ∧ Clean G.E (G.lowSet c) k ∧
    ∃ x ∈ G.V, G.Meets x c ∧ G.Meets x i ∧ 13 ≤ G.loadBoth c i x

def ThinFork (G : F59) : Prop :=
  ∃ c i, G.Sides c i ∧
    (∀ z ∈ G.V, ∀ k ∈ G.P, G.Meets z k → k=c ∨ k=i) ∧
    (G.lowSet i).length ≤ 10 ∧ (G.lowSet i).length ≤ (G.lowSet c).length ∧
    ∃ r ∈ G.V, G.Solo r c ∧
      (∀ x ∈ G.N r c, G.Meets x c) ∧
      (∀ y ∈ G.N r i, G.Meets y c ∧ (G.Solo y c ∨ G.d y i = 15)) ∧
      FourOrTwo G.E (G.lowSet i) c i r

theorem Sides.fewer (t : G.Sides c i) (side : OneSideForbidden)
    (pos : ∃ r ∈ G.V, G.Solo r c) (ord : (G.lowSet i).length ≤ (G.lowSet c).length) :
    G.HeavyFork ∨ G.ThinFork := by
  by_cases m : 11 ≤ (G.lowSet i).length
  · exact Or.inl ⟨c,i,t,t.heavy m (Nat.le_trans m ord)⟩
  obtain ⟨r,rv,s⟩ := pos
  have p := List.length_pos_iff_exists_mem.mpr
    ⟨r,G.inLowSet.mpr ⟨rv,Nat.le_of_eq (s.2 i t.jp (Ne.symm t.ij))⟩⟩
  obtain ⟨v,hv,good⟩ := tenChoice G.good (G.lowNodup i) (G.lowSub i) t.ij p (by omega)
  have vv := G.lowSub i hv
  have solo := G.lowFork t.either hv
  have vi := solo.2 i t.jp (Ne.symm t.ij)
  refine Or.inr ⟨c,i,t,fun _ h _ kp => t.twoOnly side h kp,by omega,ord,
    v,vv,solo,t.full v vv c t.ip solo.1,?_,good⟩
  intro y hy
  have yv := ((nbr_mem G.good).mp hy).1
  have nf : G.d y i ≠ 16 := by
    intro f
    have h : 15 ≤ G.d v i := t.full y yv i t.jp f v (G.rev vv hy)
    omega
  rcases t.either y yv with q|q|q
  · exact ⟨show 15 ≤ G.d y c by rw [q.1];decide,Or.inl q⟩
  · exact (nf q.1).elim
  have h : 15 ≤ G.d y i := q.2
  have := G.cap yv t.jp
  exact ⟨q.1,Or.inr (by omega)⟩

theorem twoForks (G : F59) (side : OneSideForbidden) (nm : NoMark 59 16)
    (full : G.NeighboursHigh) (buf : G.Buffered) (f : G.Fork) :
    G.HeavyFork ∨ G.ThinFork := by
  obtain ⟨c,cp,i,ip,ci,_,_,either,a,b⟩ := f
  have t : G.Sides c i := ⟨cp,ip,ci,either,nm,full,buf⟩
  rcases Nat.le_total (G.lowSet i).length (G.lowSet c).length with s|s
  · exact t.fewer side a s
  exact t.swap.fewer side b s
end Schur.F59

namespace Schur
theorem fromThin (side : OneSideForbidden)
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (b : ∀ G : F59, ¬G.CrossAt 15 G.Flat)
    (grid : ∀ G : F59, ¬G.LocalRows) (narrow : ∀ G : F59, ¬G.NarrowWindow)
    (large : ∀ G : F59, ¬G.HeavyFork) (thin : ∀ G : F59, ¬G.ThinFork) : Bound 4 58 := by
  have bad (G : F59) : False := by
    have full := G.fullOfOnly nm (p G)
    have buf := G.bufferedOfCuts full (x G) (b G)
    rcases G.commonOrFork full buf nm with ⟨c,cp,h⟩|f
    · have r : G.ClearCommon :=
        ⟨c,cp,h,G.commonNoMark nm buf cp h (grid G) side,G.getWindows side.large (grid G) full buf nm⟩
      exact G.noRegular m15 (narrow G) buf (G.regularCommon m16 full buf r)
    exact (G.twoForks side nm full buf f).elim (large G) (thin G)
  intro E V P g hp
  exact fromThreshold59 side.large (fun G _ => bad G) (fun G _ => bad G) g hp
end Schur
