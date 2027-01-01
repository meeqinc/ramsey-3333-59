import WingWheel
import WingLaws
import SixteenCases
import SixteenPlace

/-! Placing a chart with a prescribed centre. The original palette
has already been renamed to [0,1,2,3]. -/
namespace Schur.Wing
open Sixteen TriangleTree
variable {E : Edges} {A : List Nat} {s : Bool} {f : Nat → Nat}
variable {x a b t u p : Nat}

abbrev colours := List.range 4
def primary (s : Bool) := if s then 1 else 0

theorem visible (s : Bool) (h : x ∈ colours.erase (omitColour s)) :
    relabel (primary s) 2 x < 3 ∧ x = useColour s (relabel (primary s) 2 x) := by
  cases s
  · change x ∈ [0,2,3] at h
    simp at h
    rcases h with rfl|rfl|rfl <;> decide
  · change x ∈ [1,2,3] at h
    simp at h
    rcases h with rfl|rfl|rfl <;> decide

structure Tile (E : Edges) (A : List Nat) (s : Bool) (t : Nat) (f : Nat → Nat) : Prop where
  chart : t ∈ charts
  member : ∀ a, a<16 → f a ∈ A
  inj : ∀ a b, a<16 → b<16 → a≠b → f a ≠ f b
  col : ∀ a b, a<16 → b<16 → a≠b →
    E (f a) (f b) = useColour s (paint t a b) ∧ paint t a b < 3

theorem draw (g : Good E A (colours.erase (omitColour s)))
    (l : A.length = 16) (h : x ∈ A) : ∃ t f, Tile E A s t f ∧ f 0 = x := by
  have p : (colours.erase (omitColour s)).length = 3 := by cases s <;> decide
  have a : primary s ∈ colours.erase (omitColour s) := by cases s <;> decide
  have b : 2 ∈ colours.erase (omitColour s) := by cases s <;> decide
  have c : primary s ≠ 2 := by cases s <;> decide
  obtain ⟨t,f,which,d,r⟩ := place16 classify g p l a b c h
  refine ⟨t,f,⟨by simpa [charts] using which,d.member,d.distinct,?_⟩,r⟩
  intro i j hi hj ne
  obtain ⟨small,eq⟩ := visible s (g.uses _ (d.member i hi) _ (d.member j hj)
    (d.distinct i j hi hj ne))
  rw [←d.colour i j hi hj ne]
  exact ⟨eq,small⟩

set_option maxRecDepth 8192 in
theorem rim (ht : t ∈ charts) (ha : 1≤a) (hb : a<16) :
    paint t 0 a = 0 ↔ a≤5 := by
  have all : ∀ i : Fin 16, 1 ≤ i.val →
      (paint U 0 i.val = 0 ↔ i.val≤5) ∧ (paint T 0 i.val = 0 ↔ i.val≤5) := by
    decide +kernel
  have both := all ⟨a,hb⟩ ha
  simp [charts] at ht
  rcases ht with rfl|rfl
  · exact both.1
  exact both.2

set_option maxRecDepth 8192 in
theorem cycleEdge (ht : t ∈ charts) (i j : Fin 5) :
    paint t (i.val+1) (j.val+1) = paint U (i.val+1) (j.val+1) := by
  simp [charts] at ht
  rcases ht with rfl|rfl
  · rfl
  revert i j
  decide +kernel

namespace Tile
variable (c : Tile E A s t f)
include c

theorem move (hp : p ∈ motions t) :
    Tile E A s t (fun a => f (slot p a)) := by
  refine ⟨c.chart,fun a _ => c.member _ (slot_lt p a),?_,?_⟩
  · intro i j hi hj ne
    exact c.inj _ _ (slot_lt p i) (slot_lt p j)
      ((motion c.chart hp).2.2 i j hi hj ne).1
  intro i j hi hj ne
  obtain ⟨diff,col⟩ := (motion c.chart hp).2.2 i j hi hj ne
  rw [←col]
  exact c.col _ _ (slot_lt p i) (slot_lt p j) diff

theorem covers (l : A.length = 16) (h : x ∈ A) :
    ∃ a, a<16 ∧ f a=x := Sixteen.covers l c.member c.inj x h

theorem atRoot (ha : 1≤a) (hb : a<16) :
    E (f 0) (f a) = primary s ↔ a≤5 := by
  rw [(c.col _ _ (by decide) hb (by omega)).1,←rim c.chart ha hb]
  cases s <;> simp [primary,useColour]

theorem equiv (i j : Fin 5) (h : i ≠ j) :
    E (f (i.val+1)) (f (j.val+1)) = 2 ↔ paint U (i.val+1) (j.val+1) = 1 := by
  rw [(c.col (i.val+1) (j.val+1) (by omega) (by omega) (by omega)).1,cycleEdge c.chart i j]
  generalize paint U (i.val+1) (j.val+1) = k
  cases k <;> cases s <;> simp [useColour]

end Tile
end Schur.Wing
