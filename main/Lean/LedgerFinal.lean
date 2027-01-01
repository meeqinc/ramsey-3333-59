import LedgerTrace
import WindowChecks

/-! The SAT part can be checked with a single exact list comparison,
including all permitted sizes. No particular decomposition across
files or disjointness of case families is assumed. -/
namespace Schur.Join.Source.Ledger
open Rect Finish

def wanted : List Key := marked 16 ++ solo ++ marked 15 ++ five ++ four

theorem Covered.restrict {L K : List Key} (p : Covered L) (s : K ⊆ L) : Covered K := by
  refine ⟨K,?_,fun _ h => p.atKey (s h)⟩
  simp [same]

theorem ofCoverage (m15 : Half.Check 15) (m16 : Half.Check 16)
    (sat : Covered wanted) (a : EndTest endOne) (b : EndTest endTwo)
    (d : WeightTest) : Bound 4 58 := by
  refine fromWindowChecks m15 m16 (markedChecked ?_) (soloChecked ?_) (markedChecked ?_)
    (fiveChecked ?_) (fourChecked ?_) a b d
  all_goals
    apply sat.restrict
    intro k hk
    simp [wanted,hk]

theorem fromRecords (m15 : Half.Check 15) (m16 : Half.Check 16)
    {items : List Item} (sat : verify items wanted = true)
    (a : EndTest endOne) (b : EndTest endTwo) (d : WeightTest) :
    Bound 4 58 :=
  ofCoverage m15 m16 (sound sat) a b d

theorem schurFromRecords (m15 : Half.Check 15) (m16 : Half.Check 16)
    {items : List Item} (sat : verify items wanted = true)
    (a : EndTest endOne) (b : EndTest endTwo) (d : WeightTest)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromRecords m15 m16 sat a b d) ok

end Schur.Join.Source.Ledger
