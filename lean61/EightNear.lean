import CommonSecond
import NoPairBox

/-! Reducing the common-colour branch to an eight-neighbour statement.
The two local tests are explicit premises. A row contributes 15 across
the three rectangles if full, 14 otherwise. -/
namespace Schur.F59
open Price Reach DoubleHit TwoAcross
variable (G : F59) {c i j k v r : Nat}

def fullException (c x : Nat) := if G.d x c = 16 then G.exc c x else 0

structure CommonPattern (G : F59) (c : Nat) : Prop where
  cp : c ∈ G.P
  hi : G.Common c
  no : ∀ v ∈ G.V, ¬MarkAt G.E G.V G.P v c
  off : ∀ i ∈ G.P, c ≠ i → ¬G.Active i

/-- At least 79 zeros implies at least fifteen rows of length five.
With exactly 78 there are two short rows. The last alternative allows
one vertex in the whole row set to have a degree below 14. -/
def NarrowWindow : Prop :=
  ∃ c, G.CommonPattern c ∧ ∃ r ∈ G.V, G.Solo r c ∧
    total (G.N r c) (G.exc c) ≤ 7 ∧ ∃ i ∈ G.P.erase c,
    (79 ≤ G.acrossI c i r ∨
      (G.acrossI c i r = 78 ∧ total (G.N r c) (G.fullException c) ≤ 1))

theorem exactRectangleSum (hc : G.CommonPattern c) (rv : r ∈ G.V) (s : G.Solo r c) :
    total (G.P.erase c) (fun i => G.acrossI c i r) +
      total (G.N r c) (G.exc c) =
      240 + total (G.N r c) (G.fullException c) := by
  let X := G.N r c
  let K := G.P.erase c
  have xl : X.length = 16 := (degree_list G.good c r rv).symm.trans s.1
  have one (x) (hx : x ∈ X) :
      total K (fun j => deg G.E (G.N r j) c x) + G.exc c x = 15 + G.fullException c x := by
    have xv := ((nbr_mem G.good).mp hx).1
    have n : (G.N x c).length = G.d x c := (degree_list G.good c x xv).symm
    have q : total K (fun j => deg G.E (G.N r j) c x) =
        total K (fun j => deg G.E (G.N x c) j r) :=
      total_eq fun j _ => Charge.interchange G.good rv xv j c
    have a : total K (fun j => deg G.E (G.N x c) j r) = (G.N x c).length - 1 :=
      sum_degrees (G.good.neighbors xv c) r (G.rev rv hx)
    rw [q,a,n]
    have low : 15 ≤ G.d x c := hc.hi x xv
    have high := G.cap xv hc.cp
    have em := G.excLe c x
    unfold fullException
    split
    · omega
    rename_i lt
    have ne : G.exc c x ≠ 0 := fun e => lt (G.zeroExc hc.cp xv e).1
    omega
  have z := total_eq (L:=X) (f:=fun x => total K (fun j => deg G.E (G.N r j) c x) + G.exc c x)
    (g:=fun x => 15 + G.fullException c x) one
  rw [total_add,total_add,total_const,xl,swap_sum] at z
  exact z

theorem eightNear (no : ¬G.NarrowWindow) (hc : G.CommonPattern c)
    (rv : r ∈ G.V) (s : G.Solo r c) : 8 ≤ total (G.N r c) (G.exc c) := by
  apply Classical.byContradiction
  intro few
  have size : (G.P.erase c).length = 3 := by rw [List.length_erase_of_mem hc.cp,G.p]
  have a := G.exactRectangleSum hc rv s
  have b (i) (ip : i ∈ G.P.erase c) : ¬(79 ≤ G.acrossI c i r ∨
      (G.acrossI c i r = 78 ∧ total (G.N r c) (G.fullException c) ≤ 1)) :=
    fun h => no ⟨c,hc,r,rv,s,by omega,i,ip,h⟩
  by_cases t : total (G.N r c) (G.fullException c) ≤ 1
  · have h := total_le (L:=G.P.erase c) (f:=fun i => G.acrossI c i r)
      (g:=fun _ => 77) (fun i ip => by have := b i ip; omega)
    rw [total_const,size] at h
    omega
  have h := total_le (L:=G.P.erase c) (f:=fun i => G.acrossI c i r)
      (g:=fun _ => 78) (fun i ip => by have := b i ip; omega)
  rw [total_const,size] at h
  omega

namespace CommonPattern
variable {G}
theorem noMore (hc : G.CommonPattern c) (vv : v ∈ G.V) :
    G.score (G.P.erase c) v ≤ 1 := by
  obtain ⟨i,j,k,t⟩ := G.takeThree hc.cp
  exact Nat.le_of_not_gt fun e => hc.no v vv (t.asMarked (G.inMore.mpr ⟨vv,e⟩))

theorem inGroup (hc : G.CommonPattern c) (ip : i ∈ G.P.erase c) (vv : v ∈ G.V)
    (hi : G.Meets v i) : v ∈ G.singleList c i := by
  have a := G.scoreHigh ip hi
  have b := hc.noMore vv
  exact G.inSingle.mpr ⟨vv,by omega,ite_eq_left hi⟩

theorem fromGroup (_hc : G.CommonPattern c) (h : v ∈ G.singleList c i) :
    G.Meets v i := by
  have a := (G.inSingle.mp h).2.2
  unfold flag at a
  split at a
  · assumption
  contradiction

theorem lowDegrees (hc : G.CommonPattern c) (vv : v ∈ G.V)
    (ip : i ∈ G.P.erase c) :
    13 ≤ G.d v i ∧ (G.fullException c v = 0 → 14 ≤ G.d v i) := by
  have ii := List.mem_of_mem_erase ip
  have ne : i ≠ c := fun e => G.good.colors.not_mem_erase (e ▸ ip)
  obtain ⟨j,k,t⟩ := G.chosenTriple hc.cp ii ne
  have jp := List.mem_of_mem_erase t.jp
  have kp := List.mem_of_mem_erase t.kp
  by_cases u : G.exc c v = 0
  · rw [(G.zeroExc hc.cp vv u).2 i ii ne];omega
  have a := hc.noMore vv
  have b := G.cap vv hc.cp
  have d := G.sum vv
  rw [total_erase hc.cp,t.eq] at d
  have lj : G.d v j ≠ 16 := fun h => hc.off j jp t.rotate.ci ⟨v,vv,h⟩
  have lk : G.d v k ≠ 16 := fun h => hc.off k kp t.rotate.rotate.ci ⟨v,vv,h⟩
  have hj := G.cap vv jp
  have hk := G.cap vv kp
  have l : G.d v j + G.d v k ≤ 29 := by
    rw [t.scores] at a
    unfold flag at a
    split at a <;> split at a <;> split at a <;> omega
  unfold fullException
  split <;> omega

end CommonPattern
end Schur.F59
