import MarkedPool

/-! Permutations used when one or both receiving charts may be full.
For X and Y we only use ordinary permutations, since the order of the
two palettes changes with the two arms. The sending chart may have to
exchange colours 0 and 1. -/
namespace Schur.Join.Marked
open Sixteen
variable {t n h : Nat} {b : Bool}

def High (n t : Nat) := (n=15 ∨ n=16) ∧ (t=U ∨ t=T)

def amount (n t : Nat) :=
  if n=15 then Orbit.mult t else if t=U then 160 else 32

def number (n t : Nat) (b : Bool) (h : Nat) :=
  if n=15 then (if b then reverse15 t else Orbit.mapsFor t) >>> (60*h)
  else (if b then reverse16 t else ordinary16 t) >>> (64*h)

def act (n t : Nat) (b : Bool) (h : Nat) := slot (number n t b h)
def flip (b : Bool) := if b then exchange else id

def fast (t z : Nat) (b : Bool) :=
  (List.range 16).all fun a =>
  (List.range 16).all fun d =>
    a == d || (slot z a != slot z d &&
      flip b (paint t (slot z a) (slot z d)) == paint t a d)
theorem fast_ok {t z : Nat} {b : Bool} (ok : fast t z b) :
    Change 16 t 16 t (slot z) (flip b) := by
  have row (a d : Nat) (ha : a < 16) (hd : d < 16) (h : a ≠ d) :
      slot z a ≠ slot z d ∧ flip b (paint t (slot z a) (slot z d)) = paint t a d := by
    have x := List.all_eq_true.mp (List.all_eq_true.mp ok a (List.mem_range.mpr ha))
      d (List.mem_range.mpr hd)
    simpa [h] using x
  exact ⟨rfl,⟨fun a _ => Nat.mod_lt _ (by decide : 0 < 16),
    fun a d ha hd h => (row a d ha hd h).1⟩,fun a d ha hd h => (row a d ha hd h).2⟩


def block (t : Nat) (b : Bool) (j : Nat) :=
  (List.range 16).all fun a => fast t (number 16 t b (j+a)) b

def RangeOK (t : Nat) (b : Bool) (l r : Nat) :=
  ∀ j, l ≤ j → j < r → Change 16 t 16 t (act 16 t b j) (flip b)

theorem testBlock {l : Nat} (ok : block t b l) : RangeOK t b l (l+16) := by
  intro j lo hi
  have v := List.all_eq_true.mp ok (j-l) (List.mem_range.mpr (by omega))
  change fast t (number 16 t b (l+(j-l))) b at v
  rw [Nat.add_sub_of_le lo] at v
  exact fast_ok v

theorem unite {l m r : Nat} (a : RangeOK t b l m) (v : RangeOK t b m r) :
    RangeOK t b l r := by
  intro j lo hi
  by_cases h : j < m
  · exact a j lo h
  exact v j (Nat.le_of_not_gt h) hi

set_option maxHeartbeats 40000000
set_option maxRecDepth 24576
theorem partUfalse0 : block U false 0 := by decide +kernel
theorem partUfalse16 : block U false 16 := by decide +kernel
theorem partUfalse32 : block U false 32 := by decide +kernel
theorem partUfalse48 : block U false 48 := by decide +kernel
theorem partUfalse64 : block U false 64 := by decide +kernel
theorem partUfalse80 : block U false 80 := by decide +kernel
theorem partUfalse96 : block U false 96 := by decide +kernel
theorem partUfalse112 : block U false 112 := by decide +kernel
theorem partUfalse128 : block U false 128 := by decide +kernel
theorem partUfalse144 : block U false 144 := by decide +kernel
theorem allUfalse : RangeOK U false 0 160 :=
  unite (unite (unite (unite (unite (unite (unite (unite (unite (testBlock partUfalse0) (testBlock partUfalse16)) (testBlock partUfalse32)) (testBlock partUfalse48)) (testBlock partUfalse64)) (testBlock partUfalse80)) (testBlock partUfalse96)) (testBlock partUfalse112)) (testBlock partUfalse128)) (testBlock partUfalse144)

theorem partUtrue0 : block U true 0 := by decide +kernel
theorem partUtrue16 : block U true 16 := by decide +kernel
theorem partUtrue32 : block U true 32 := by decide +kernel
theorem partUtrue48 : block U true 48 := by decide +kernel
theorem partUtrue64 : block U true 64 := by decide +kernel
theorem partUtrue80 : block U true 80 := by decide +kernel
theorem partUtrue96 : block U true 96 := by decide +kernel
theorem partUtrue112 : block U true 112 := by decide +kernel
theorem partUtrue128 : block U true 128 := by decide +kernel
theorem partUtrue144 : block U true 144 := by decide +kernel
theorem allUtrue : RangeOK U true 0 160 :=
  unite (unite (unite (unite (unite (unite (unite (unite (unite (testBlock partUtrue0) (testBlock partUtrue16)) (testBlock partUtrue32)) (testBlock partUtrue48)) (testBlock partUtrue64)) (testBlock partUtrue80)) (testBlock partUtrue96)) (testBlock partUtrue112)) (testBlock partUtrue128)) (testBlock partUtrue144)

theorem partTfalse0 : block T false 0 := by decide +kernel
theorem partTfalse16 : block T false 16 := by decide +kernel
theorem allTfalse : RangeOK T false 0 32 :=
  unite (testBlock partTfalse0) (testBlock partTfalse16)

theorem partTtrue0 : block T true 0 := by decide +kernel
theorem partTtrue16 : block T true 16 := by decide +kernel
theorem allTtrue : RangeOK T true 0 32 :=
  unite (testBlock partTtrue0) (testBlock partTtrue16)


theorem smallBank (ht : t=U ∨ t=T) :
    (List.range (amount 15 t)).all (fun h => Orbit.checkMap t (number 15 t b h) b) := by
  cases b
  · exact Orbit.allMoves ht
  rcases ht with rfl|rfl <;> decide +kernel

theorem move (hi : High n t) (small : h < amount n t) :
    Change n t n t (act n t b h) (flip b) := by
  rcases hi with ⟨rfl|rfl,ht⟩
  · have ok := List.all_eq_true.mp (smallBank (b:=b) ht) h (List.mem_range.mpr small)
    exact Orbit.checkMap_ok (p:=number 15 t b h) (flip:=b) ok
  rcases ht with rfl|rfl <;> cases b
  · exact allUfalse h (Nat.zero_le _) small
  · exact allUtrue h (Nat.zero_le _) small
  · exact allTfalse h (Nat.zero_le _) small
  · exact allTtrue h (Nat.zero_le _) small

end Schur.Join.Marked
