import FiniteTransfer
import ResidualInput
import LedgerFinal

/-! Use only the strict upper triangle, with no symmetry assumption on
the input function. The implication from a Bound has no positivity
hypothesis on the number of colours. -/
namespace Schur

theorem toFiniteRamsey {M k : Nat} (h : Bound k M)
    (f : Fin (M+1) → Fin (M+1) → Fin k) :
    ∃ a b d, a < b ∧ b < d ∧ f a b = f a d ∧ f a b = f b d := by
  apply Classical.byContradiction
  intro bad
  let u (a : Nat) : Fin (M+1) := if z : a<M+1 then ⟨a,z⟩ else ⟨0,by omega⟩
  let E : Edges := fun a b => (f (u (min a b)) (u (max a b))).val
  have sym (a b : Nat) : E a b = E b a := by simp only [E,Nat.min_comm a b,Nat.max_comm a b]
  have ord {a b : Nat} (ab : a<b) : E a b = (f (u a) (u b)).val := by
    simp only [E,Nat.min_eq_left (Nat.le_of_lt ab),Nat.max_eq_right (Nat.le_of_lt ab)]
  have asc {a b : Nat} (ab : a<b) (bn : b<M+1) : u a < u b := by
    have an : a<M+1 := Nat.lt_trans ab bn
    simp only [u,dite_eq_left an,dite_eq_left bn]
    exact ab
  have ordered {a b d : Nat} (ab : a<b) (bd : b<d) (dn : d<M+1)
      (p : E a b = E a d) (q : E a b = E b d) : False := by
    rw [ord ab,ord (Nat.lt_trans ab bd)] at p
    rw [ord ab,ord bd] at q
    exact bad ⟨u a,u b,u d,asc ab (Nat.lt_trans bd dn),asc bd dn,Fin.ext p,Fin.ext q⟩
  have g : Good E (List.range (M+1)) (List.range k) := by
    refine ⟨List.nodup_range,List.nodup_range,fun x _ y _ => sym x y,
      fun _ _ _ _ _ => List.mem_range.mpr (Fin.isLt _),?_⟩
    intro x hx y hy z hz xy xz yz p q
    have xn := List.mem_range.mp hx
    have yn := List.mem_range.mp hy
    have zn := List.mem_range.mp hz
    have a : E y x = E x y := sym _ _
    have b : E z x = E x z := sym _ _
    have c : E z y = E y z := sym _ _
    by_cases s : x<y
    · by_cases t : y<z
      · exact ordered s t zn p q.symm
      by_cases v : x<z
      · exact ordered v (by omega) yn p.symm (by rw [c,q,p])
      exact ordered (a:=z) (b:=x) (by omega) s yn (by rw [b,c,q,p]) (by rw [b,p])
    by_cases t : x<z
    · exact ordered (a:=y) (b:=x) (by omega) t zn (by rw [a,q]) (by rw [a,p])
    by_cases v : y<z
    · exact ordered v (by omega) xn (by rw [a,q]) (by rw [b,q,p])
    exact ordered (a:=z) (b:=y) (by omega) (by omega) xn (by rw [c,b,q,p]) (by rw [a,c,q])
  have z := h g List.length_range
  rw [List.length_range] at z
  omega

theorem finiteEquivalence {M k : Nat} (pos : 0<k) :
    Bound k M ↔ ∀ f : Fin (M+1) → Fin (M+1) → Fin k,
      ∃ a b d, a < b ∧ b < d ∧ f a b = f a d ∧ f a b = f b d := by
  constructor
  · exact fun h f => toFiniteRamsey h f
  intro h E V P g hp
  exact fromFiniteRamsey pos h g hp

open Join Source Rect Finish Source.Ledger

theorem ramsey59FromChecks (m15 : Half.Check 15) (m16 : Half.Check 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (one : EndTest endOne) (two : EndTest endTwo) (weight : WeightTest)
    (f : Fin 59 → Fin 59 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ f a b = f a d ∧ f a b = f b d :=
  toFiniteRamsey (fromLocalChecks m15 m16 nm p x five four one two weight) f

theorem ramsey59FromRecords (m15 : Half.Check 15) (m16 : Half.Check 16)
    {items : List Item} (sat : verify items wanted = true)
    (one : EndTest endOne) (two : EndTest endTwo) (weight : WeightTest)
    (f : Fin 59 → Fin 59 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ f a b = f a d ∧ f a b = f b d :=
  toFiniteRamsey (fromRecords m15 m16 sat one two weight) f

theorem schur7FromRecords (m15 : Half.Check 15) (m16 : Half.Check 16)
    {items : List Item} (sat : verify items wanted = true)
    (one : EndTest endOne) (two : EndTest endTwo) (weight : WeightTest)
    (χ : Nat → Fin 7) :
    ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a+b ≤ 12223 ∧ χ a = χ b ∧ χ (a+b) = χ a :=
  schur7_of_ramsey59 (ramsey59FromRecords m15 m16 sat one two weight) χ

end Schur
