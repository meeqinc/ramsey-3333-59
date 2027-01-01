import LedgerFinal
import PatchIndex

/-! The first and second mixed checks may independently use the compiled
chart tests or the tests on exposed subgraphs. No success of a search is
postulated outside of the explicit arguments. -/
namespace Schur.Join.Source.Ledger
open Rect Finish

theorem orderedOfCoverage (m15 : Half.Reps 15) (m16 : Half.Reps 16)
    (sat : Covered wanted) (a : EndTest endOne) (b : EndTest endTwo)
    (d : WeightTest) : Bound 4 58 := by
  refine fromTenSearches m15 m16 (markedChecked ?_) (soloChecked ?_) (markedChecked ?_)
    (fiveChecked ?_) (fourChecked ?_) (byOne a) (byTwo b) (byWeight d)
  all_goals
    apply sat.restrict
    intro k hk
    simp [wanted,hk]

theorem mixed {n : Nat} (h : Half.Check n ∨ Patch.Excluded n) : Half.Reps n :=
  h.elim Half.necessity Patch.enough

theorem fromPatches (m15 : Patch.Excluded 15) (m16 : Patch.Excluded 16)
    {items : List Item} (sat : verify items wanted = true)
    (a : EndTest endOne) (b : EndTest endTwo) (d : WeightTest) :
    Bound 4 58 :=
  orderedOfCoverage (Patch.enough m15) (Patch.enough m16) (sound sat) a b d

theorem schurFromPatches (m15 : Patch.Excluded 15) (m16 : Patch.Excluded 16)
    {items : List Item} (sat : verify items wanted = true)
    (a : EndTest endOne) (b : EndTest endTwo) (d : WeightTest)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromPatches m15 m16 sat a b d) ok

end Schur.Join.Source.Ledger
