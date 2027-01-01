import MixedFinal
import DenseLinks

/-! Conditions when filling either one reserved row or two reserved rows.
The order of the columns of a reserved row can depend on the partial assignment.
The lower bound 2 is used only in the two-row case. -/
namespace Schur.Join.Rect.Finish
open Reorder (Flag Two)
open Board Sixteen Slots Profile
variable {F : Edges} {w : Flag} {t u a b i j : Nat} {A B S : List Nat}

def free (t a j : Nat) (F : Edges) (A : List Nat) (c : Nat) :=
  ∀ x ∈ A, xInk t a x = c → word F 16 x j ≠ c

theorem allowed (p : Base F 16 14 t u) (h : Common F)
    (ha : a<16) (hj : j<14) (s : ∀ x ∈ A, x<16 ∧ a≠x) :
    free t a j F A (word F 16 a j) := by
  intro x hx e
  obtain ⟨r,d⟩ := s x hx
  rw [← e]
  exact (pairLaw p ha r d h.right).crossing _ hj e.symm

theorem forced (p : Base F 16 14 t u) (h : Common F)
    (ha : a<16) (s : ∀ x ∈ A, x<16 ∧ a≠x) (nd : S.Nodup) (sub : S ⊆ List.range 14)
    (lock : ∀ j ∈ S, ∀ c < 4, free t a j F A c → c=0) : S.length ≤ 5 := by
  have d : S ⊆ support 14 (word F 16 a) := by
    intro j hj
    have k := List.mem_range.mp (sub hj)
    exact List.mem_filter.mpr ⟨sub hj,beq_iff_eq.mpr
      (lock _ hj _ (colourBound p ha _ k) (allowed p h ha k s))⟩
  have v := card_subset nd d
  rw [zeros ha] at v
  have q := h.counts _ ha
  unfold rowCount at q
  omega

def zeroes (F : Edges) (a : Nat) (L : List Nat) :=
  total L fun i => if word F 16 a i = 0 then 1 else 0

theorem widths (ha : a<16) (ord : (A++B).Perm (List.range 14)) :
    zeroes F a A ≤ rowCount F a ∧ rowCount F a ≤ zeroes F a A + B.length := by
  let v (i) := if word F 16 a i = 0 then 1 else 0
  have e : rowCount F a = zeroes F a A + zeroes F a B := by
    have z : rowCount F a = total (List.range 14) v := by
      apply total_eq
      intro i _
      by_cases h : F (row a) (col 16 i) = 0 <;> simp [v,word,bit,outsideRow ha,h]
    rw [z,← permTotal ord v]
    simp [zeroes,total,v]
  have x : zeroes F a B ≤ total B (fun _ => 1) := by
    apply total_le
    intro i _
    split <;> omega
  rw [total_const,Nat.mul_one] at x
  omega

theorem tryRow (p : Base F 16 14 t u) (h : Common F)
    (ha : a<16) (ord : (A++B).Perm (List.range 14)) :
    zeroes F a A ≤ 5 ∧ 4 ≤ zeroes F a A + B.length ∧
    Row 14 u (word F 16 a) ∧ (rowCount F a = 4 → Path (yInk u) (support 14 (word F 16 a))) := by
  have x := widths (F:=F) ha ord
  have y := h.counts a ha
  exact ⟨by omega,by omega,rowLaw p ha (h.left _ ha) h.right,shapeFour p ha (h.left _ ha)⟩

theorem tryOne (p : Base F 16 14 t u) (hj : j<14) : colCount F j ≤ 5 := by
  let D := nbr F (List.range (size 16 14)) (col 16 j) 1
  let L := (List.range 16).filter (fun i => word F 16 i j == 1)
  have sub : L.map row ⊆ D := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hi,e⟩ := List.mem_filter.mp hi
    have a := List.mem_range.mp hi
    have r := List.mem_range.mpr (rowLt a 14)
    exact (nbr_mem p.good).mpr ⟨r,outsideRow a j,(p.good.symm _
      (List.mem_range.mpr (colLt hj 16)) _ r).trans (beq_iff_eq.mp e)⟩
  have small : (L.map row).length ≤ 5 := by
    have g := p.good.neighbors (List.mem_range.mpr (colLt hj 16)) 1
    have nd : L.Nodup := List.filter_sublist.nodup List.nodup_range
    apply Half.twoMissing p.good (nd.map row (fun _ _ => different)) (fun _ h =>
      ((nbr_mem p.good).mp (sub h)).1)
    intro x hx y hy ne
    refine ⟨?_,fun e => g.colors.not_mem_erase (e ▸ g.uses _ (sub hx) _ (sub hy) ne)⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    rw [p.rows _ _ (List.mem_range.mp (List.mem_filter.mp ha).1)
      (List.mem_range.mp (List.mem_filter.mp hb).1) (fun e => ne (congrArg row e))]
    simp [skip]
  have eq : (L.map row).length = used F (List.range 16) j := by
    rw [List.length_map]
    suffices ∀ K : List Nat, (K.filter (fun i => word F 16 i j == 1)).length =
        used F K j from this _
    intro K
    induction K with
    | nil => rfl
    | cons i K ih =>
      by_cases e : F (row i) (col 16 j) = 1 <;>
        simp [word,used,total,e] at ih ⊢ <;> omega
  have l := (partialCount (A:=List.range 16) (B:=[]) p (by simp) hj).2
  rw [eq] at small
  simp at l
  omega

theorem tryTwo (p : Base F 16 14 t u) (h : Two F w) (hj : j<14)
    (ord : (A++a::B).Perm (List.range 16)) :
    (5 ≤ used F A j → word F 16 a j ≠ 1) ∧
    (used F A j + B.length < 2 → word F 16 a j = 1) := by
  have q : ((A++[a])++B).Perm (List.range 16) := by simpa using ord
  have u := partialCount p q hj
  have z := h.2.2.1 j hj
  have e : used F (A++[a]) j = used F A j + if word F 16 a j = 1 then 1 else 0 := by
    by_cases h : F (row a) (col 16 j) = 1 <;> simp [used,total,word,h]
  rw [e] at u
  split at u <;> constructor <;> intros <;> omega

end Schur.Join.Rect.Finish
