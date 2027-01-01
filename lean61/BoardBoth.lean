import BoardFlat
import BoardContact
import BoardTurn

/-! For a fixed placement an arbitrary one of the five old vertices of
the last group may be selected as anchor. The selector can depend on
the placement, and need not be the same for different SAT instances. -/
namespace Schur.Join.Board
open Sixteen Orbit
variable {G : F59} {s c r i j k nz nw a e y d : Nat} {m : Tables}
  {u v : Nat → Nat}

def Anchored (m : Tables) (u v : Nat → Nat) : Prop :=
  ∃ z < 5, ∀ E, View E m u v 14 14 → StarZ E m 14 → StarW E m 14 14 z → False

theorem forbidden (t : Anchored m u v) (rest : m.rest.length = 5)
    (dc : G.d r c = 14) (dk : G.d r k = 14) : ¬Realises G s c r i j k m u v := by
  intro p
  obtain ⟨z,hz,h⟩ := t
  obtain ⟨E,w⟩ := twoStars (a:=z) p (by omega)
  rw [dc,dk] at w
  exact h E w.1 w.2.1 w.2.2

def SoloTest : Prop :=
  ∀ e y a, (e,y,a) ∈ Contact.placements →
    Anchored (contactSheet e y) (contactX e) (contactY y a)

theorem contactRest (e y : Nat) : (contactSheet e y).rest.length = 5 := by
  change (sectionOf 16 (Contact.ft e) 0 2).length = 5
  unfold Contact.ft
  split <;> decide +kernel

theorem contacts (test : SoloTest) : Contact.Absent := by
  intro e y a h G s c r i j k q
  obtain ⟨dc,dk,p⟩ := contactChart h q
  exact forbidden (test e y a h) (contactRest e y) dc dk p

def FourTest : Prop :=
  ∀ e a d, (e,a,d) ∈ finalCases 4 →
    Anchored (decode e) (flatX (decode e) a) (flatY (decode e) d)

theorem fours (test : FourTest) : Orbit.Excluded 4 := by
  intro e a d h G s c r i j k _ more pair
  have l := flatLayout (.inl rfl) h
  have len := (which.mp l).1.2.2.2.2
  obtain ⟨dc,dk⟩ := more rfl
  exact forbidden (test e a d h) (by omega) dc dk (flatChart (.inl rfl) l pair)

end Schur.Join.Board
