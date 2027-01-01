import FanReady
import FanFullUU0
import FanShortUU0
import FanFullUT0
import FanShortUT0
import FanFullTU0
import FanShortTU0
import FanFullTT0
import FanShortTT0
import FanFullTT1
import FanShortTT1
import FanFullTT2
import FanShortTT2

namespace Schur.Fan
open Wing Sixteen
variable {q : Window} {t x d : Nat}

theorem complete (ht : t ∈ charts) (hx : x ∈ charts) (hd : d ∈ rotations t x) :
    refuted ⟨t,x,d⟩ 0 ∧ refuted ⟨t,x,d⟩ 3 := by
  simp [charts] at ht hx
  have diff : U ≠ T := by decide
  rcases ht with rfl|rfl <;> rcases hx with rfl|rfl <;> simp [rotations,diff] at hd
  · subst d;exact ⟨doneFullUU0,doneShortUU0⟩
  · subst d;exact ⟨doneFullUT0,doneShortUT0⟩
  · subst d;exact ⟨doneFullTU0,doneShortTU0⟩
  rcases hd with rfl|rfl|rfl
  · exact ⟨doneFullTT0,doneShortTT0⟩
  · exact ⟨doneFullTT1,doneShortTT1⟩
  exact ⟨doneFullTT2,doneShortTT2⟩

end Schur.Fan
