import Exceptions

/-!
One can spend one of the sixteen rows on the possible short row. This avoids
the S and X hypotheses in the reduction to the exceptional rectangle.
-/
namespace Schur.F59
open Reach DoubleHit

theorem dropOneOfSixteen {L : List Nat} {f e : Nat → Nat} (size : L.length = 16)
    (top : ∀ x ∈ L, f x ≤ 5) (amount : 79 ≤ total L f)
    (long : ∀ x ∈ L, e x = 0 → f x = 5) (few : total L e ≤ 5) :
    ∃ h ∈ L, total (L.erase h) e ≤ 4 ∧ ∀ x ∈ L.erase h, f x = 5 := by
  by_cases all : ∀ x ∈ L, f x = 5
  · obtain ⟨h,hl,maximal⟩ := peak (H:=L) e (by omega)
    refine ⟨h,hl,?_,fun x hx => all x (List.mem_of_mem_erase hx)⟩
    have t := total_le (g:=fun _ => e h) maximal
    rw [total_const,size] at t
    rw [total_erase hl] at few t
    omega
  have short : ∃ h ∈ L, f h ≠ 5 := by
    apply Classical.byContradiction
    intro no
    exact all (fun h hl => Classical.byContradiction (fun a => no ⟨h,hl,a⟩))
  obtain ⟨h,hl,hf⟩ := short
  have cap := top h hl
  have pos : e h ≠ 0 := fun z => hf (long h hl z)
  rw [total_erase hl] at few amount
  refine ⟨h,hl,by omega,?_⟩
  intro x hx
  have xl := List.mem_of_mem_erase hx
  have cx := top x xl
  have b : total ((L.erase h).erase x) f ≤ total ((L.erase h).erase x) (fun _ => 5) :=
    total_le fun u hu => top u (List.mem_of_mem_erase (List.mem_of_mem_erase hu))
  rw [total_const,List.length_erase_of_mem hx,List.length_erase_of_mem hl,size] at b
  rw [total_erase hx] at amount
  omega

variable (G : F59) {i j r : Nat}
theorem fiveNear (ip : i ∈ G.P) (count : G.exceptionCount i ≤ 15) :
    ∃ r ∈ G.V, G.Solo r i ∧ total (G.N r i) (G.exc i) ≤ 5 := by
  apply Classical.byContradiction
  intro bad
  have h : total G.V (fun _ => 6) ≤ total G.V
      (fun v => total (G.N v i) (G.exc i) + 6 * G.exc i v) := by
    apply total_le
    intro v vv
    by_cases e : G.exc i v = 0
    · have b : ¬ total (G.N v i) (G.exc i) ≤ 5 := fun q => bad ⟨v,vv,G.zeroExc ip vv e,q⟩
      omega
    omega
  rw [total_const,G.n,total_add,total_mul] at h
  have b := G.exceptionSum i
  unfold exceptionCount at count b
  omega

def FifteenRows : Prop := ∃ i ∈ G.P, G.Common i ∧ G.exceptionCount i ≤ 15 ∧
    ∃ r ∈ G.V, G.Solo r i ∧ ∃ j ∈ G.P.erase i, ∃ h ∈ G.N r i,
      total ((G.N r i).erase h) (G.exc i) ≤ 4 ∧
      ∀ x ∈ (G.N r i).erase h, deg G.E (G.N r j) i x = 5

theorem fifteenOfNoHits (pair : HighPairForbidden)
    (two : ¬G.TwoSolo) (three : ¬G.ThreeCut) : G.FifteenRows := by
  obtain ⟨i,ip,h⟩ := G.common23 two three
  have b := G.capTotal ip (G.fiveMax pair two three ip h)
  obtain ⟨r,rv,solo,few⟩ := G.fiveNear ip b
  obtain ⟨j,jk,amt⟩ := G.longRows ip h rv solo few
  have jp := List.mem_of_mem_erase jk
  have ji : j ≠ i := fun e => G.good.colors.not_mem_erase (e ▸ jk)
  have sz : (G.N r i).length = 16 := (degree_list G.good i r rv).symm.trans solo.1
  refine ⟨i,ip,h,b,r,rv,solo,j,jk,dropOneOfSixteen sz ?_ amt ?_ few⟩
  · intro x hx
    have xv := ((nbr_mem G.good).mp hx).1
    have q := Charge.threeDegree (G.good.neighbors xv i)
       (by rw [List.length_erase_of_mem ip,G.p]) jk (G.rev rv hx)
    exact Nat.le_trans (Nat.le_of_eq (Charge.interchange G.good rv xv j i)) q.1
  · intro x hx e
    have xv := ((nbr_mem G.good).mp hx).1
    exact Charge.row G.good G.p ip jp (Ne.symm ji) rv hx (G.zeroExc ip xv e).1

theorem alternative15 (pair : HighPairForbidden) :
    G.FifteenRows ∨ G.TwoSolo ∨ G.ThreeCut := by
  by_cases h : G.TwoSolo
  · exact Or.inr (Or.inl h)
  by_cases t : G.ThreeCut
  · exact Or.inr (Or.inr t)
  exact Or.inl (G.fifteenOfNoHits pair h t)
end Schur.F59

namespace Schur
theorem fromFifteenRows (pair : HighPairForbidden)
    (localGrid : ∀ G : F59, ¬G.FifteenRows)
    (two : ∀ G : F59, ¬G.TwoSolo) (threeCut : ∀ G : F59, ¬G.ThreeCut) :
    Bound 4 58 := by
  have bad (G : F59) : False :=
    localGrid G (G.fifteenOfNoHits pair (two G) (threeCut G))
  intro E V P g n
  exact fromThreshold59 pair (fun G _ => bad G) (fun G _ => bad G) g n
end Schur
