import RippleGeometry
import Ripple0UU0
import Ripple1UU0
import Ripple2UU0
import Ripple3UU0
import Ripple4UU0
import Ripple0TT0
import Ripple1TT0
import Ripple2TT0
import Ripple3TT0
import Ripple4TT0
import Ripple0UT0
import Ripple1UT0
import Ripple2UT0
import Ripple3UT0
import Ripple4UT0
import Ripple0TU0
import Ripple1TU0
import Ripple2TU0
import Ripple3TU0
import Ripple4TU0
import Ripple0TT1
import Ripple1TT1
import Ripple2TT1
import Ripple3TT1
import Ripple4TT1
import Ripple0TT2
import Ripple1TT2
import Ripple2TT2
import Ripple3TT2
import Ripple4TT2

namespace Schur.Ripple
open Wing Sixteen
variable {q : Window} {t x d : Nat}

def allLevels (q : Window) := ∀ m, m≤4 → refuted q m
theorem levels (a : refuted q 0) (b : refuted q 1) (c : refuted q 2) (d : refuted q 3)
    (e : refuted q 4) : allLevels q := by
  intro m hm
  rcases (by omega : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4) with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  exact e

theorem complete (ht : t ∈ charts) (hx : x ∈ charts) (hd : d ∈ rotations t x) :
    allLevels ⟨t,x,d⟩ := by
  simp [charts] at ht hx
  have diff : U ≠ T := by decide
  rcases ht with rfl|rfl <;> rcases hx with rfl|rfl <;> simp [rotations,diff] at hd
  · subst d;exact levels done0UU0 done1UU0 done2UU0 done3UU0 done4UU0
  · subst d;exact levels done0UT0 done1UT0 done2UT0 done3UT0 done4UT0
  · subst d;exact levels done0TU0 done1TU0 done2TU0 done3TU0 done4TU0
  rcases hd with rfl|rfl|rfl
  · exact levels done0TT0 done1TT0 done2TT0 done3TT0 done4TT0
  · exact levels done0TT1 done1TT1 done2TT1 done3TT1 done4TT1
  exact levels done0TT2 done1TT2 done2TT2 done3TT2 done4TT2
end Schur.Ripple
