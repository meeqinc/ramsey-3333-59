import JoinFactors

/-! Independently change the two receiving charts.  The checker reads
a word number and the index of a previously verified permutation.
The size of each shorter list is explicit. -/
namespace Schur.Join.Orbit
open Sixteen Walk
variable {t n a : Nat} {W : List Nat}

def mult (t : Nat) : Nat := if t = U then 10 else 2

def width (t n : Nat) : Nat :=
  if t = U then (if n = 4 then 12 else 11) else (if n = 4 then 72 else 55)

def stem (t n a : Nat) : List Nat :=
  (List.range n).map (slot (repData t n >>> (20*a)))

def action (t i : Nat) := slot (mapsFor t >>> (60*i))
def allMaps (t : Nat) :=
  (List.range (mult t)).all fun i => checkMap t (mapsFor t >>> (60*i)) false

def matchWord (t n s : Nat) (w : List Nat) : Bool :=
  let a := (s % 2048) / 16
  let i := s % 16
  a < width t n && i < mult t && (stem t n a).map (action t i) == w

def checkSequence (t n : Nat) : Nat → List (List Nat) → Bool
  | _, [] => true
  | s, w::ws => matchWord t n s w && checkSequence t n (s >>> 11) ws

def accepted (t n : Nat) := checkSequence t n (stepData t n) (walks t n)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem allMoves (h : t = U ∨ t = T) : allMaps t := by
  rcases h with rfl|rfl <;> decide +kernel

theorem acceptsU4 : accepted U 4 := by decide +kernel
theorem acceptsU5 : accepted U 5 := by decide +kernel
theorem acceptsT4 : accepted T 4 := by decide +kernel
theorem acceptsT5 : accepted T 5 := by decide +kernel

theorem accepts (h : t = U ∨ t = T) (l : n = 4 ∨ n = 5) : accepted t n := by
  rcases h with rfl|rfl <;> rcases l with rfl|rfl
  · exact acceptsU4
  · exact acceptsU5
  · exact acceptsT4
  exact acceptsT5

theorem validAction (h : t = U ∨ t = T) (p : a < mult t) :
    Change 15 t 15 t (action t a) id :=
  checkMap_ok (List.all_eq_true.mp (allMoves h) a (List.mem_range.mpr p))

theorem assigned {M : List (List Nat)} {s : Nat} (h : checkSequence t n s M) (w : W ∈ M) :
    ∃ a i, a < width t n ∧ i < mult t ∧ (stem t n a).map (action t i) = W := by
  induction M generalizing s with
  | nil => contradiction
  | cons v vs ih =>
    simp only [checkSequence,matchWord,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases List.mem_cons.mp w with e|y
    · exact ⟨_,_,h.1.1.1,h.1.1.2,h.1.2.trans e.symm⟩
    exact ih h.2 y

theorem compress (h : t = U ∨ t = T) (l : n = 4 ∨ n = 5) (w : W ∈ walks t n) :
    ∃ a x, a < width t n ∧ Change 15 t 15 t x id ∧ (stem t n a).map x = W := by
  obtain ⟨a,i,b,c,d⟩ := assigned (accepts h l) w
  exact ⟨a,_,b,validAction h c,d⟩
end Schur.Join.Orbit
