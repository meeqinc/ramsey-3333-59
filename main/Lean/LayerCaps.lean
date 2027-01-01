import LayerSizes

/-! A single marked 15-point chart. In a dense pair of marks the
four points form two disjoint edges in the remaining high colour.
A pentagon avoiding that colour and all own marks meets the four
away marks in at most one point. -/
namespace Schur.Join.Layer
open Sixteen
variable {t n : Nat} {u v : List Nat} {w : Tags}

def bare (t : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (bare t n).flatMap fun a =>
    a :: if a.all (fun j => paint t n j != 0) then [a ++ [n]] else []

def rings (t : Nat) := (bare t 15).filter (fun a => a.length == 5)

def sideLimits (t : Nat) (u v : List Nat) : Bool :=
  decide (u.length ≤ 5 ∧ 3*u.length+v.length ≤ 16) &&
  if 4 ≤ u.length ∧ 3 ≤ v.length then
    u.all fun x => deg (paint t) u 0 x == 1
  else true

def clips (t : Nat) (u v : List Nat) : Bool :=
  if u.length=4 ∧ 3 ≤ v.length then (rings t).all fun Q =>
    if v.all (fun x => !Q.contains x) then
      decide ((u.filter fun x => Q.contains x).length ≤ 1)
    else true
  else true

def singleCheck (t : Nat) := (words t 15).all fun w =>
    (sideLimits t w.own w.away && sideLimits t w.away w.own) && clips t w.away w.own

set_option maxRecDepth 65536
set_option maxHeartbeats 160000000
theorem singleU : singleCheck U := by decide +kernel
theorem singleT : singleCheck T := by decide +kernel

theorem singleResult (h : t=U ∨ t=T) (hw : w ∈ words t 15) :
    (sideLimits t w.own w.away ∧ sideLimits t w.away w.own) ∧ clips t w.away w.own := by
  have H : singleCheck t := h.elim (fun e => e.symm ▸ singleU) (fun e => e.symm ▸ singleT)
  simpa only [Bool.and_eq_true] using List.all_eq_true.mp H w hw

theorem inBare (t : Nat) (p : Nat → Bool) (n : Nat)
    (h : ∀ i, i < n → p i → ∀ j, j < i → p j → paint t i j ≠ 0) :
    (List.range n).filter p ∈ bare t n := by
  induction n with
  | zero => simp [bare]
  | succ n ih =>
    have p' := ih (fun i hi => h i (by omega))
    rw [List.range_succ,List.filter_append,bare]
    apply List.mem_flatMap.mpr
    refine ⟨_,p',?_⟩
    by_cases u : p n
    · have ok : ((List.range n).filter p).all (fun j => paint t n j != 0) := by
        apply List.all_eq_true.mpr
        intro j hj
        obtain ⟨hj,e⟩ := List.mem_filter.mp hj
        simpa using h n (by omega) u j (List.mem_range.mp hj) e
      simp [u,ok]
    simp [u]

theorem limited (r : sideLimits t u v) :
    u.length ≤ 5 ∧ 3*u.length+v.length ≤ 16 ∧
    (4 ≤ u.length → 3 ≤ v.length → ∀ x ∈ u, deg (paint t) u 0 x = 1) := by
  simp only [sideLimits,Bool.and_eq_true] at r
  obtain ⟨a,b⟩ := r
  obtain ⟨c,d⟩ := of_decide_eq_true a
  refine ⟨c,d,?_⟩
  intro h k
  simpa [h,k,List.all_eq_true] using b

theorem clipped (r : clips t u v) (a : u.length = 4) (b : 3 ≤ v.length)
    (Q : List Nat) (hq : Q ∈ rings t) (clear : ∀ x ∈ v, x ∉ Q) :
    (u.filter fun x => Q.contains x).length ≤ 1 := by
  have clean : v.all (fun x => !Q.contains x) := by simpa [List.all_eq_true] using clear
  simp only [clips,a,b,and_self,ite_true] at r
  have z := List.all_eq_true.mp r Q hq
  rw [ite_eq_left clean] at z
  exact of_decide_eq_true z

end Schur.Join.Layer
