import BoardPack
import CompactCNF

/-! An independently computed sufficient condition for the actual input
of a solver.  Overwriting a cell is safe: the most recent reason alone
must justify the colours it allows. Entries outside the board and
diagonal entries have no effect. -/
namespace Schur.Join.Source
open Board Encoding Encoding.Augmented
abbrev Grid := Array (List Nat)

structure Cell where
  x : Nat
  y : Nat
  allowed : List Nat
  deriving Repr

def eqCell (x y c : Nat) : Cell := ⟨x,y,[c]⟩
def Cell.TrueOf (z : Cell) (E : Edges) := E z.x z.y ∈ z.allowed
def TrueOf (L : List Cell) (E : Edges) := ∀ z ∈ L, z.TrueOf E
def index (x y : Nat) := 59*x + y
def colors (K : Grid) (x y : Nat) :=
  (K[index (max x y) (min x y)]?).getD [0,1,2,3]
def freeGrid : Grid := Array.replicate (59*59) [0,1,2,3]
def record (K : Grid) (z : Cell) :=
  if z.x < 59 ∧ z.y < 59 ∧ z.x ≠ z.y then
    K.setIfInBounds (index (max z.x z.y) (min z.x z.y)) z.allowed
  else K
def add (K : Grid) (L : List Cell) := L.foldl record K
def rename (f : Nat → Nat) (z : Cell) : Cell := ⟨f z.x,f z.y,z.allowed⟩
def translated (f : Nat → Nat) (L : List Cell) := L.map (rename f)

variable {E F : Edges} {K : Grid} {z : Cell} {A B : List Cell}
  {x y c : Nat} {f : Nat → Nat}

theorem eq_iff : (eqCell x y c).TrueOf E ↔ E x y = c := by
  simp [Cell.TrueOf,eqCell]

theorem both : TrueOf (A++B) E ↔ TrueOf A E ∧ TrueOf B E := by
  simp only [TrueOf,List.mem_append]
  grind

theorem changes (h : TrueOf A (pull F f)) : TrueOf (translated f A) F := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  exact h z hz

theorem blank (g : OK 59 E) : Fits 59 E (colors freeGrid) := by
  intro x a y b
  have w := List.mem_range.mp (g.uses x (List.mem_range.mpr a) y
    (List.mem_range.mpr (by omega)) (by omega))
  have pen : E x y ∈ [0,1,2,3] := by simp; omega
  unfold colors freeGrid
  rw [Array.getElem?_replicate]
  split <;> exact pen

theorem write (g : OK 59 E) (h : Fits 59 E (colors K)) (t : z.TrueOf E) :
    Fits 59 E (colors (record K z)) := by
  unfold record
  split
  · rename_i v
    intro x a y b
    have p := h x a y b
    unfold colors at *
    rw [Array.getElem?_setIfInBounds]
    split
    · rename_i equality
      split
      · change E x y ∈ z.allowed
        unfold index at equality
        rcases (by omega : (x=z.x ∧ y=z.y) ∨ (x=z.y ∧ y=z.x)) with d|d
        · rw [d.1,d.2]
          exact t
        rw [g.symm x (List.mem_range.mpr a) y (List.mem_range.mpr (by omega)),d.1,d.2]
        exact t
      · exact (show E x y ∈ [0,1,2,3] from by
          have p := List.mem_range.mp (g.uses x (List.mem_range.mpr a) y
            (List.mem_range.mpr (by omega)) (by omega))
          simp; omega)
    exact p
  exact h

theorem writes (g : OK 59 E) (h : Fits 59 E (colors K)) (t : TrueOf A E) :
    Fits 59 E (colors (add K A)) := by
  induction A generalizing K with
  | nil => exact h
  | cons z A ih =>
    exact ih (write g h (t z (by simp))) (fun a u => t a (List.mem_cons_of_mem _ u))

theorem read (g : OK 59 E) (h : Fits 59 E (colors K)) (a : x < 59) (b : y < 59)
    (ne : x ≠ y) : E x y ∈ colors K x y := by
  rcases Nat.lt_or_gt_of_ne ne with t|t
  · rw [g.symm x (List.mem_range.mpr a) y (List.mem_range.mpr b)]
    simpa [colors,Nat.max_comm x y,Nat.min_comm x y] using h y b x t
  exact h x a y t

end Schur.Join.Source
