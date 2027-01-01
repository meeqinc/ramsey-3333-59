import LocalInputs
import SourceVariable

/-! The five SAT obligations use explicit placement lists and a finite
checker of the reconstructed inputs.  A proof that the checks pass and
that the individual inputs are refuted is still required. -/
namespace Schur
open Join Source Rect

theorem fromSourceInputs
    (m15 : MixedTest 15) (m16 : MixedTest 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (one : Tests Fifteen) (two : Tests FourteenRows)
    (large : LayerTest) (weighted : Tests Weights) : Bound 4 58 :=
  fromLocalInputs m15 m16 (markProof nm) (soloProof p) (markProof x)
    (fiveProof five) (fourProof four) one two large weighted

theorem schurFromSourceInputs
    (m15 : MixedTest 15) (m16 : MixedTest 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (one : Tests Fifteen) (two : Tests FourteenRows)
    (large : LayerTest) (weighted : Tests Weights)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromSourceInputs m15 m16 nm p x five four one two large weighted) ok

end Schur
