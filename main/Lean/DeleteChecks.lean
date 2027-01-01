import DropFinish
import FiniteWindow

/-! A 60-vertex theorem requiring only three inputs already used
at order 59. No hypothesis at all from the old order-60 runs. -/
namespace Schur
open Join Board Source Rect Finish Source.Ledger

theorem replyChecks (x : CheckedMarked 15) (f : CheckedFive) (H : F59) :
    H.Reply :=
  H.replyOfTwo (Marked.second (cuts (markCases (markProof x))) H)
    (Orbit.fiveRows (fives (fiveCases (fiveProof f))) H)

theorem threeChecks60 (m : Half.Check 16) (x : CheckedMarked 15) (f : CheckedFive) :
    Bound 4 59 :=
  byDeletion (replyChecks x f)
    (Mixed.mixed (by decide) (Rect.mixed (Half.reps (Half.necessity m))))

theorem finiteThree60 (m : Half.Check 16) (x : CheckedMarked 15) (f : CheckedFive)
    (χ : Fin 60 → Fin 60 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ χ a b = χ a d ∧ χ a b = χ b d :=
  toFiniteRamsey (threeChecks60 m x f) χ

def smaller60 : List Join.Source.Ledger.Key := Join.Source.Ledger.marked 15 ++ Join.Source.Ledger.five

theorem fromLedger60 (m : Half.Check 16) (sat : Covered smaller60) : Bound 4 59 := by
  refine threeChecks60 m (markedChecked (sat.restrict ?_)) (fiveChecked (sat.restrict ?_))
  all_goals intro k hk; simp [smaller60,hk]

theorem ramsey60FromRecords (m : Half.Check 16) {items : List Item}
    (sat : verify items smaller60 = true) (χ : Fin 60 → Fin 60 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ χ a b = χ a d ∧ χ a b = χ b d :=
  toFiniteRamsey (fromLedger60 m (sound sat)) χ

theorem schurThree60 (m : Half.Check 16) (x : CheckedMarked 15) (f : CheckedFive)
    {w : Nat → Nat} {N : Nat} (ok : Valid w 7 N) : N ≤ 12433 :=
  conditionalBase (threeChecks60 m x f) ok

end Schur
