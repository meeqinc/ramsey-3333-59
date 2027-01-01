import DenseBits
import RectOrder

/-! Edges among the five neighbours and the activation rule for rows
not in the initial five. All statements refer to the two labelled X
charts in the proof. -/
namespace Schur.Join.Rect.Profile
open Reorder Board Sixteen Pentagon Slots
variable {t a b c i j : Nat}

def arcColour (i j : Nat) : Nat :=
  let k := i-j + (j-i)
  if k=1 ∨ k=4 then 2 else 3

def arcs (t a : Nat) :=
  let v := wheel t a 1
  v.length == 5 && ((around t a 1).all fun x => v.contains x) &&
    (List.range 5).all fun i => (List.range 5).all fun j =>
      i == j || xInk t (nth v i) (nth v j) == arcColour i j

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 18000 in
theorem arcTable (x : t=U ∨ t=T) : (List.range 16).all (arcs t) = true := by
  rcases x with rfl|rfl <;> decide +kernel

def PairOf (t a b : Nat) :=
  let q := around t a 1
  if a=b || q.contains b then true else ((around t b 1).filter q.contains).length == 2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 18000 in
theorem twoSteps (x : t=U ∨ t=T) :
    ((List.range 16).all fun a => (List.range 16).all (PairOf t a)) = true := by
  rcases x with rfl|rfl <;> decide +kernel

theorem wheelSize (x : t=U ∨ t=T) (ha : a<16) : (wheel t a 1).length = 5 :=
  eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (arcTable x) a (List.mem_range.mpr ha))).1).1

theorem indexOf (x : t=U ∨ t=T) (ha : a<16) (hb : b<16)
    (ne : b≠a) (q : xInk t a b = 1) : ∃ i < 5, nth (wheel t a 1) i = b := by
  have m := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (arcTable x) a (List.mem_range.mpr ha))).1).2
  have v := List.all_eq_true.mp m b (by simp [around,hb,ne,q])
  have l := List.idxOf_lt_length_iff.mpr (List.contains_iff_mem.mp v)
  exact ⟨_,Nat.lt_of_lt_of_eq l (wheelSize x ha),by
    rw [nth,List.getElem?_eq_getElem l,List.getElem_idxOf l];rfl⟩

theorem arc (x : t=U ∨ t=T) (ha : a<16) (p : i<5) (q : j<5) (d : i≠j) :
    xInk t (nth (wheel t a 1) i) (nth (wheel t a 1) j) = arcColour i j := by
  have l := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (arcTable x) a (List.mem_range.mpr ha))).2
  have e := List.all_eq_true.mp (List.all_eq_true.mp l i (List.mem_range.mpr p)) j
    (List.mem_range.mpr q)
  simpa [d] using e

theorem activate (x : t=U ∨ t=T) (ha : a<16) (hb : b<16) (ne : a≠b)
    (d : b ∉ around t a 1) :
    ((around t b 1).filter (around t a 1).contains).length = 2 := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp (twoSteps x) a (List.mem_range.mpr ha))
    b (List.mem_range.mpr hb)
  simpa [PairOf,ne,d] using e

end Schur.Join.Rect.Profile
