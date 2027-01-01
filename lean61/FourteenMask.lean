import SixteenTree

/-! Fourteen vertices. A partial assignment is a set of triples (x,c,y).
The two kinds of local exclusion are a common neighbour and a full
five-element neighbourhood not yet containing the other endpoint. -/

namespace Schur.Fourteen
open Charge Sixteen

abbrev V := List.range 14
abbrev P := List.range 3
abbrev Valid (C : Edges) := Good C V P
def Known (C : Edges) (s : Nat) : Prop := ∀ a b c, a < 14 → b < 14 → c < 3 →
  s.testBit (pos a c + b) → a ≠ b ∧ C a b = c
def edge (a b : Nat) : Bool := a < b && b < 14

variable {C : Edges} {s a b c : Nat}

theorem empty (C : Edges) : Known C 0 := by
  intro _ _ _ _ _ _ e
  simp at e

theorem colour (v : Valid C) (q : edge a b) : C a b < 3 := by
  simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at q
  exact List.mem_range.mp (v.uses a (List.mem_range.mpr (Nat.lt_trans q.1 q.2))
    b (List.mem_range.mpr q.2) (Nat.ne_of_lt q.1))

theorem Known.more (h : Known C s) (v : Valid C) (q : edge a b) (e : C a b = c) :
    Known C (put s a b c) := by
  have hc : c < 3 := e ▸ colour v q
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨ab,hb⟩ := q
  have ha := Nat.lt_trans ab hb
  intro x y k hx hy hk hp
  simp only [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hp
  rcases hp with (hp|hp)|hp
  · exact h x y k hx hy hk hp
  · unfold pos at hp
    have : x = a := by omega
    have : y = b := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨Nat.ne_of_lt ab,e⟩
  · unfold pos at hp
    have : x = b := by omega
    have : y = a := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨Nat.ne_of_gt ab,(v.symm b (List.mem_range.mpr hb) a (List.mem_range.mpr ha)).trans e⟩

def seven (w : Nat) : Nat :=
  (0xfb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691d6cb23b238dab238da8da691b238da8da6918da691691448
    >>> (3*w)) % 8
def digit (s n : Nat) := if s.testBit n then 1 else 0
def cnt (s : Nat) := seven (s%128) + seven ((s >>> 7)%128)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem seven_count : ∀ x : Fin 128, seven x.val = total (List.range 7) (digit x.val) :=
  by decide +kernel

theorem seven_part (r : Nat) : seven (r%128) = total (List.range 7) (digit r) := by
  refine (seven_count ⟨r%128,Nat.mod_lt _ (by decide)⟩).trans (total_eq ?_)
  intro i hi
  have lt := List.mem_range.mp hi
  change digit (r%2^7) i = digit r i
  unfold digit
  rw [Nat.testBit_mod_two_pow]
  simp [lt]

theorem cnt_eq (r : Nat) : cnt r = total V (digit r) := by
  rw [cnt,seven_part,seven_part]
  change _ = total (List.range (7+7)) (digit r)
  rw [List.range_add]
  simp only [total,List.map_append,List.map_map,List.sum_append]
  congr 2

def full (s a b c : Nat) : Bool :=
  5 ≤ cnt (s >>> pos a c) && !s.testBit (pos a c + b)

theorem Known.room (h : Known C s) (v : Valid C) (ha : a < 14) (hb : b < 14)
    (ab : a ≠ b) (hc : c < 3) (e : C a b = c) : full s a b c = false := by
  have top := (threeDegree v rfl (List.mem_range.mpr hc) (List.mem_range.mpr ha)).1
  have bv : b ∈ V := List.mem_range.mpr hb
  have less : total (V.erase b) (digit (s >>> pos a c)) ≤ total (V.erase b) (bit C c a) := by
    refine total_le ?_
    intro i hi
    have iv := List.mem_range.mp (List.mem_of_mem_erase hi)
    simp only [digit,Nat.testBit_shiftRight]
    split
    · rename_i yes
      have u := h a i c ha iv hc yes
      simp [bit,u]
    · omega
  by_cases z : s.testBit (pos a c + b) = true
  · simp [full,z]
  have zero : digit (s >>> pos a c) b = 0 := by simp [digit,Nat.testBit_shiftRight,z]
  have one : bit C c a b = 1 := by simp [bit,ab,e]
  unfold deg at top
  rw [total_erase bv,one] at top
  have bound : cnt (s >>> pos a c) < 5 := by
    rw [cnt_eq,total_erase bv,zero]
    omega
  simp [full,Nat.not_le.mpr bound]

def cross (s a b c : Nat) := (((s >>> pos a c) &&& (s >>> pos b c)) &&& 16383) != 0
def blocked (s a b c : Nat) := cross s a b c || full s a b c || full s b a c

theorem Known.unblocked (h : Known C s) (v : Valid C) (q : edge a b)
    (e : C a b = c) : blocked s a b c = false := by
  have hc : c < 3 := e ▸ colour v q
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨ab,hb⟩ := q
  have ha := Nat.lt_trans ab hb
  have sym := (v.symm b (List.mem_range.mpr hb) a (List.mem_range.mpr ha)).trans e
  rw [blocked,h.room v ha hb (Nat.ne_of_lt ab) hc e,h.room v hb ha (Nat.ne_of_gt ab) hc sym]
  suffices (((s >>> pos a c) &&& (s >>> pos b c)) &&& 16383) = 0 by simp [cross,this]
  apply Classical.byContradiction
  intro bad
  obtain ⟨d,hd⟩ := Nat.exists_testBit_of_ne_zero bad
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hd
  have u : d < 14 := by
    apply Classical.byContradiction
    intro t
    have w : (16383 : Nat) < 2^d := Nat.lt_of_lt_of_le (by decide : 16383 < 2^14)
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow w).symm.trans hd.2)
  obtain ⟨ad,x⟩ := h a d c ha u hc hd.1.1
  obtain ⟨bd,y⟩ := h b d c hb u hc hd.1.2
  exact v.triangle a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) d (List.mem_range.mpr u)
    (Nat.ne_of_lt ab) ad bd (e.trans x.symm) (y.trans e.symm)

end Schur.Fourteen
