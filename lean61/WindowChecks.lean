import MixedProof
import WeightProof

/-! Branches of the 59-vertex proof. The five rectangular premises at
this layer require only the local tests on table entries, in the order
of the chosen representatives. All ten checks are explicit hypotheses. -/
namespace Schur
open Join Source Rect Finish

theorem fromWindowChecks
    (m15 : Half.Check 15) (m16 : Half.Check 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (a : EndTest endOne) (b : EndTest endTwo) (d : WeightTest) : Bound 4 58 :=
  fromTenSearches (Half.necessity m15) (Half.necessity m16) nm p x five four
    (byOne a) (byTwo b) (byWeight d)

theorem schurFromWindowChecks
    (m15 : Half.Check 15) (m16 : Half.Check 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (a : EndTest endOne) (b : EndTest endTwo) (d : WeightTest)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromWindowChecks m15 m16 nm p x five four a b d) ok
end Schur
