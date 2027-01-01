import WingUU0
import WingUT0
import WingTU0
import WingTT0
import WingTT1
import WingTT2

/-! Independent changes of coordinates on the two charts. The common
five slots form a pentagon. The kernel checks the automorphisms, the
possible cyclic orders, and the reduction to the six named inputs. -/
namespace Schur.Wing
open Sixteen

def charts := [U,T]
def rotations (t x : Nat) := if t=T ∧ x=T then [0,1,2] else [0]
def motions (t : Nat) :=
  if t=U then
    [0xfedcba9876543210,0xefbcd89a67234510,0xdefbc9a678345120,0xedcbf6a987154320,
     0xcdefba6789451230,0xdcbfe76a98215430,0xbcdef6789a512340,0xcbfed876a9321540,
     0xbfedc9876a432150,0xfbcde789a6123450]
  else [0xfedcba9876543210,0xdefbc9a678345120]

def wheels :=
  [[0,1,2,3,4,5],[0,1,5,4,3,2],[0,2,1,5,4,3],[0,2,3,4,5,1],[0,3,2,1,5,4],
   [0,3,4,5,1,2],[0,4,3,2,1,5],[0,4,5,1,2,3],[0,5,4,3,2,1],[0,5,1,2,3,4]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem ringOrders : ∀ a b c d e : Fin 5,
    paint U (a.val+1) (b.val+1) = 1 →
    paint U (b.val+1) (c.val+1) = 1 →
    paint U (c.val+1) (d.val+1) = 1 →
    paint U (d.val+1) (e.val+1) = 1 →
    paint U (e.val+1) (a.val+1) = 1 →
    [0,a.val+1,b.val+1,c.val+1,d.val+1,e.val+1] ∈ wheels := by
  decide +kernel

def validMotion (t w : Nat) :=
  slot w 0 == 0 &&
  ((List.range 16).all fun a =>
    ((a ≥ 1 && a ≤ 5) == (slot w a ≥ 1 && slot w a ≤ 5)) &&
    ((List.range 16).all fun b =>
      a == b || (slot w a != slot w b && paint t (slot w a) (slot w b) == paint t a b)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem allValid : charts.all (fun t => (motions t).all (validMotion t)) = true := by
  decide +kernel

variable {t x p d a b : Nat} {w : List Nat}

theorem motion (ht : t ∈ charts) (hp : p ∈ motions t) :
    slot p 0 = 0 ∧
    (∀ a, 1≤a → a≤5 → 1≤slot p a ∧ slot p a ≤5) ∧
    ∀ a b, a<16 → b<16 → a≠b →
      slot p a ≠ slot p b ∧ paint t (slot p a) (slot p b) = paint t a b := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp allValid t ht) p hp
  simp only [validMotion,Bool.and_eq_true,beq_iff_eq] at v
  refine ⟨v.1,?_,?_⟩
  · intro q h l
    have r := (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp v.2 q (List.mem_range.mpr (by omega)))).1
    simpa [h,l] using r
  intro i j hi hj ne
  have r := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp v.2 i (List.mem_range.mpr hi))).2
  simpa [ne] using List.all_eq_true.mp r j (List.mem_range.mpr hj)

def aligned (w : List Nat) (a b d : Nat) :=
  (List.range 5).all fun i => w[slot b (i+1)]?.getD 0 == slot a ((i+d)%5+1)

def arrange (t x : Nat) (w : List Nat) :=
  (motions t).any fun a => (motions x).any fun b =>
    (rotations t x).any (aligned w a b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem allArrangements :
    (charts.all fun t => charts.all fun x => wheels.all (arrange t x)) = true := by
  decide +kernel

theorem coordinate (ht : t ∈ charts) (hx : x ∈ charts) (hw : w ∈ wheels) :
    ∃ a ∈ motions t, ∃ b ∈ motions x, ∃ d ∈ rotations t x,
      ∀ i, 1≤i → i≤5 → w[slot b i]?.getD 0 = slot a ((i-1+d)%5+1) := by
  have q := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp allArrangements t ht) x hx) w hw
  obtain ⟨a,ha,u⟩ := List.any_eq_true.mp q
  obtain ⟨b,hb,v⟩ := List.any_eq_true.mp u
  obtain ⟨d,hd,c⟩ := List.any_eq_true.mp v
  refine ⟨a,ha,b,hb,d,hd,?_⟩
  intro i l r
  have a := List.all_eq_true.mp c (i-1) (List.mem_range.mpr (by omega))
  simpa only [show i-1+1=i by omega,beq_iff_eq] using a

theorem sixClosed (ht : t ∈ charts) (hx : x ∈ charts) (hd : d ∈ rotations t x) :
    Closed ⟨t,x,d⟩ := by
  simp [charts] at ht hx
  have diff : U ≠ T := by decide
  rcases ht with rfl|rfl <;> rcases hx with rfl|rfl <;> simp [rotations,diff] at hd
  · subst d;exact coverUU0
  · subst d;exact coverUT0
  · subst d;exact coverTU0
  rcases hd with rfl|rfl|rfl
  · exact coverTT0
  · exact coverTT1
  · exact coverTT2

end Schur.Wing
