import RectLabels

/-! The two fourteen-bit lanes used to read a restriction of a row.
The bit operations here are on naturals. All the packed values are
bounded by 2^28, including a double copy of a support. -/
namespace Schur.Join.Rect.Profile
open Reorder Board
variable {n i : Nat} {F : Edges} {P Q : Nat → Bool}

def lane (n : Nat) (P : Nat → Bool) :=
  (((List.range n).filter P).map (fun i => 2^i : Nat → Nat)).sum

theorem nextLane : lane (n+1) P = lane n P + if P n then 2^n else 0 := by
  cases h : P n <;> simp [lane,List.range_succ,h]

theorem laneSmall : lane n P < 2^n := by
  induction n with
  | zero => simp [lane]
  | succ n ih =>
    rw [nextLane,Nat.pow_succ]
    split <;> omega

theorem atBit : (lane n P).testBit i = (decide (i<n) && P i) := by
  induction n with
  | zero => simp [lane]
  | succ n ih =>
    rw [nextLane]
    by_cases e : i=n
    · subst i
      cases h : P n <;> simp [← Nat.or_two_pow_eq_add_of_lt laneSmall,Nat.testBit_or,ih]
    have l : i<n+1 ↔ i<n := by omega
    cases h : P n <;> simp [← Nat.or_two_pow_eq_add_of_lt laneSmall,Nat.testBit_or,ih,
      Ne.symm e,l]

def lanes (P Q : Nat → Bool) := 2^14 * lane 14 Q + lane 14 P

theorem packed : lanes P Q < 2^28 := by
  have l := laneSmall (P:=P) (n:=14)
  have r := laneSmall (P:=Q) (n:=14)
  unfold lanes
  change lane 14 P < 16384 at l
  change lane 14 Q < 16384 at r
  change 16384 * lane 14 Q + lane 14 P < 268435456
  omega

theorem atLane : (lanes P Q).testBit i =
    ((decide (14≤i) && (decide (i-14<14) && Q (i-14))) || (decide (i<14) && P i)) := by
  rw [lanes,Nat.two_pow_add_eq_or_of_lt laneSmall,Nat.testBit_or,Nat.mul_comm,
    Nat.testBit_mul_two_pow,atBit,atBit]

theorem restrict (T : Nat → Bool) :
    lanes P Q &&& lanes T T = lanes (fun i => P i && T i) (fun i => Q i && T i) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,atLane,atLane,atLane]
  by_cases h : i<14
  · simp [h,Nat.not_le.mpr h]
  by_cases m : i-14<14 <;> simp [h,Nat.le_of_not_lt h,m]

def lo (v : Nat → Nat) (j : Nat) := v j % 2 == 1
def hi (v : Nat → Nat) (j : Nat) := v j / 2 == 1

theorem splitSum (v : Nat → Nat) (h : ∀ j < n, v j < 4) :
    (((List.range n).filter P).map (fun j => mark j (v j))).sum =
    16384 * lane n (fun j => hi v j && P j) + lane n (fun j => lo v j && P j) := by
  induction n with
  | zero => simp [lane]
  | succ n ih =>
    have l := h n (Nat.lt_succ_self n)
    have ih' := ih (fun _ hj => h _ (Nat.lt_succ_of_lt hj))
    rw [List.range_succ,List.filter_append,List.map_append,List.sum_append,ih',nextLane,nextLane]
    rcases (show v n=0 ∨ v n=1 ∨ v n=2 ∨ v n=3 by omega) with e|e|e|e <;>
      cases d : P n <;> simp [d,hi,lo,mark,e] <;> omega

def encoded (v : Nat → Nat) := lanes (lo v) (hi v)

theorem readBack (v : Nat → Nat) (h : ∀ j < 14, v j < 4) :
    encoded v &&& lanes P P =
    (((List.range 14).filter P).map (fun j => mark j (v j))).sum := by
  rw [encoded,restrict,splitSum v h]
  rfl

end Schur.Join.Rect.Profile
