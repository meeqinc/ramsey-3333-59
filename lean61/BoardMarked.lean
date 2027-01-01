import BoardMarkedBounds
import MarkedProof

/-! Use the actual overlap words from the list of marked targets.
The receiver's degree in the sending colour remains free when the
sender has degree 16, including the possibility of 15 or 16. -/
namespace Schur.Join.Board
open Marked
variable {G : F59} {s c r i j k h n : Nat}

def markedX (h : Nat) := decodeOn (dest h).left (dx h)
def markedY (h : Nat) := decodeOn (dest h).right (dy h)

theorem markedChart (inside : belongs n h) (sat : At G s c r i j k h) :
    Realises G s c r i j k (dest h) (markedX h) (markedY h) := by
  have lt : h < 5918 := by
    unfold belongs at inside
    split at inside <;> simp only [decide_eq_true_eq] at inside <;> omega
  obtain ⟨f,g,w,p,x,y⟩ := sat
  have ok := Bool.and_eq_true_iff.mp (MarkedBounds.total h (Nat.zero_le _) lt)
  exact ofNames p .rfl .rfl ok.1 ok.2 x y

def Mark (n : Nat) : Prop :=
  ∀ h, belongs n h → ∀ nz nw, (n = 15 → nz ≤ 14) →
    ∀ E, ¬View E (dest h) (markedX h) (markedY h) nz nw

theorem mark (test : Mark n) (h : Nat) (inside : belongs n h)
    (G : F59) (s c r i j k : Nat) (low : n=15 → G.d r c ≤ 14) :
    ¬At G s c r i j k h := by
  intro sat
  obtain ⟨E,v⟩ := numbered (markedChart inside sat)
  exact test h inside _ _ low E v

end Schur.Join.Board
