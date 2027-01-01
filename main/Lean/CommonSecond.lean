import ForkClear

namespace Schur

/-- Local test on 15 rows and all the columns, allowing rows with
14 neighbours in the column colour if they are full in the row colour. -/
def MixedSideForbidden (n : Nat) : Prop :=
  ∀ {E : Edges} {V P : List Nat}, Good E V P → P.length = 4 →
  ∀ r ∈ V, ∀ c ∈ P, ∀ i ∈ P, c ≠ i → 15 ≤ deg E V c r → deg E V i r = n →
  ∀ X : List Nat, X.Nodup → X ⊆ nbr E V r c → X.length = 15 →
  (∀ x ∈ X, PairAt E V c i x ∨ (deg E V c x = 16 ∧ deg E V i x = 14)) →
  (∀ y ∈ nbr E V r i, 15 ≤ deg E V c y) → False

namespace F59
variable (G : F59) {c i v : Nat}

theorem monoInCommon (cp : c ∈ G.P) (hc : G.Common c) (vv : v ∈ G.V)
    (one : G.One v) : G.Solo v c := by
  obtain ⟨j,_,q⟩ := one
  by_cases e : c = j
  · exact e.symm ▸ q
  have a := q.2 c cp e
  have b : 15 ≤ G.d v c := hc v vv
  omega

theorem mixedSideNot {n s : Nat} (mixed : MixedSideForbidden n) (cp : c ∈ G.P) (ip : i ∈ G.P)
    (ci : c ≠ i) (hc : G.Common c) (sv : s ∈ G.V) (h : G.d s i = n)
    (X : List Nat) (nd : X.Nodup) (sub : X ⊆ G.N s c) (size : 15 ≤ X.length)
    (ok : ∀ x ∈ X, G.One x ∨ G.Meets x i) : False := by
  apply mixed G.good G.p s sv c cp i ip ci (hc s sv) h (X.take 15)
    ((List.take_sublist 15 X).nodup nd) ((List.take_sublist 15 X).subset.trans sub)
    (by rw [List.length_take,Nat.min_eq_left size])
  · intro x hx
    have h' := (List.take_sublist 15 X).subset hx
    have xv := ((nbr_mem G.good).mp (sub h')).1
    rcases ok x h' with one|hi
    · have u := G.monoInCommon cp hc xv one
      exact Or.inr ⟨u.1,u.2 i ip (Ne.symm ci)⟩
    exact Or.inl ⟨hc x xv,hi⟩
  exact fun y hy => hc y ((nbr_mem G.good).mp hy).1

/-- A colour other than the common one is never full.
No assumption on the number of marked vertices or short rows is needed. -/
theorem onlyCommonFull (mixed : MixedSideForbidden 16)
    (full : G.NeighboursHigh) (buf : G.Buffered) (cp : c ∈ G.P) (hc : G.Common c)
    (ip : i ∈ G.P) (ci : c ≠ i) : ¬ G.Active i := by
  rintro ⟨s,sv,eq⟩
  have nd : (G.N s c).Nodup := List.filter_sublist.nodup (G.good.vertices.erase s)
  have sz : 15 ≤ (G.N s c).length :=
    Nat.le_trans (hc s sv) (Nat.le_of_eq (degree_list G.good c s sv))
  refine G.mixedSideNot mixed cp ip ci hc sv eq (G.N s c) nd (fun _ h => h) sz ?_
  intro x hx
  by_cases h : G.One x
  · exact Or.inl h
  exact Or.inr (G.bReceives full buf ip ⟨s,sv,eq⟩ ((nbr_mem G.good).mp hx).1 h)

def RegularCommon : Prop := ∃ c ∈ G.P, G.Common c ∧
    (∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c) ∧
    (∀ i ∈ G.P, c ≠ i → ¬G.Active i) ∧ G.ThreeWindows

theorem regularCommon (mixed : MixedSideForbidden 16)
    (full : G.NeighboursHigh) (buf : G.Buffered) (com : G.ClearCommon) :
    G.RegularCommon := by
  obtain ⟨c,cp,h,no,w⟩ := com
  exact ⟨c,cp,h,no,fun _ ip => G.onlyCommonFull mixed full buf cp h ip,w⟩

theorem secondProfile (cp : c ∈ G.P) (ip : i ∈ G.P) (ci : c ≠ i)
    (hc : G.Common c) (none : ∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c)
    (off : ¬G.Active i) (vv : v ∈ G.V) (hi : G.Meets v i) :
    G.d v i = 15 ∧
    ∀ j k, G.Triple c i j k →
      (G.d v c = 15 ∧ G.d v j = 14 ∧ G.d v k = 14) ∨
      (G.d v c = 16 ∧ ((G.d v j = 13 ∧ G.d v k = 14) ∨
        (G.d v j = 14 ∧ G.d v k = 13))) := by
  have a : G.d v i ≠ 16 := fun h => off ⟨v,vv,h⟩
  have b := G.cap vv ip
  have val : G.d v i = 15 := by unfold Meets at hi;omega
  refine ⟨val,?_⟩
  intro j k t
  have c1 : 15 ≤ G.d v c := hc v vv
  have c2 := G.cap vv cp
  have low {u} (up : u ∈ G.P) (cu : c ≠ u) (iu : i ≠ u) : ¬15 ≤ G.d v u :=
    fun d => none v vv ⟨i,ip,u,up,ci,cu,iu,hi,d⟩
  have lj := low (List.mem_of_mem_erase t.jp) t.rotate.ci t.ij
  have lk := low (List.mem_of_mem_erase t.kp) t.rotate.rotate.ci t.ik
  have total := G.sum vv
  rw [total_erase cp,t.eq] at total
  omega
end F59

theorem fromRegular (side : OneSideForbidden) (mixed : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (b : ∀ G : F59, ¬G.CrossAt 15 G.Flat)
    (grid : ∀ G : F59, ¬G.LocalRows)
    (common : ∀ G : F59, G.NeighboursHigh → G.Buffered → ¬G.LocalRows → ¬G.RegularCommon)
    (fork : ∀ G : F59, G.NeighboursHigh → G.Buffered → ¬G.ClearFork) : Bound 4 58 :=
  fromClear side nm p x b grid
    (fun G a u h v => common G a u h (G.regularCommon mixed a u v)) fork
end Schur
