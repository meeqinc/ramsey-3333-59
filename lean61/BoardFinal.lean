import BoardPack
import ElevenLists

/-! The SAT-based families are phrased in the numbering of the actual
inputs. Local non-SAT checks are separate remaining hypotheses. -/
namespace Schur
open Join Board

theorem fromBoardInputs
    (m15 : Mixed.Excluded 15) (m16 : Mixed.Excluded 16)
    (nm : MarkedInputs 16) (p : SoloInputs) (x : MarkedInputs 15)
    (five : FiveInputs) (four : FourInputs)
    (one : Twin.Exclude Twin.Wide) (two : Twin.Exclude Twin.Exact)
    (large : Layer.ExcludeTests) (weighted : Twin.Exclude Twin.Weighted) : Bound 4 58 :=
  fromElevenLists m15 m16 (cuts (markCases nm)) (contacts (soloCases p))
    (cuts (markCases x)) (fives (fiveCases five)) (fours (fourCases four))
    one two large weighted

theorem schurFromBoardInputs
    (m15 : Mixed.Excluded 15) (m16 : Mixed.Excluded 16)
    (nm : MarkedInputs 16) (p : SoloInputs) (x : MarkedInputs 15)
    (five : FiveInputs) (four : FourInputs)
    (one : Twin.Exclude Twin.Wide) (two : Twin.Exclude Twin.Exact)
    (large : Layer.ExcludeTests) (weighted : Twin.Exclude Twin.Weighted)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromBoardInputs m15 m16 nm p x five four one two large weighted) ok

end Schur
