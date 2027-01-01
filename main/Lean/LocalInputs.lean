import BoardFinal
import RectLayer
import RectWindow
import RectWeight

/-! Eleven local tests. None of these assumptions mentions an
unspecified ambient graph. The statements for the six rectangular
tests use at most 32 vertices each (the centre is included). -/
namespace Schur
open Join Board Rect

theorem fromLocalInputs
    (m15 : MixedTest 15) (m16 : MixedTest 16)
    (nm : MarkedInputs 16) (p : SoloInputs) (x : MarkedInputs 15)
    (five : FiveInputs) (four : FourInputs)
    (one : Tests Fifteen) (two : Tests FourteenRows)
    (large : LayerTest) (weighted : Tests Weights) : Bound 4 58 :=
  fromBoardInputs (Rect.mixed m15) (Rect.mixed m16) nm p x five four
    (Rect.wide one) (Rect.short two) (Rect.layer large) (Rect.weighted weighted)

theorem schurFromLocalInputs
    (m15 : MixedTest 15) (m16 : MixedTest 16)
    (nm : MarkedInputs 16) (p : SoloInputs) (x : MarkedInputs 15)
    (five : FiveInputs) (four : FourInputs)
    (one : Tests Fifteen) (two : Tests FourteenRows)
    (large : LayerTest) (weighted : Tests Weights)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromLocalInputs m15 m16 nm p x five four one two large weighted) ok

end Schur
