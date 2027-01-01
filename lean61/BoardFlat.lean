import BoardNames
import JoinFinal

/-! The two families with charts of size 15. Only the labels on the finite
list and the numbered 59-vertex edge constraints remain in the hypotheses. -/
namespace Schur.Join.Board
open Sixteen Walk Orbit
variable {G : F59} {s c r i j k b a d e t n : Nat} {m : Tables}

def flatX (m : Tables) (a : Nat) := decodeOn (leftOrd m) (xword m a)
def flatY (m : Tables) (d : Nat) := decodeOn (rightOrd m) (yword m d)

theorem validStem (ht : t=U ∨ t=T) (hn : n=4 ∨ n=5) (ha : a < width t n) :
    valid 15 (stem t n a) := by
  have ok : (List.range (width t n)).all fun z => valid 15 (stem t n z) := by
    rcases ht with rfl|rfl <;> rcases hn with rfl|rfl <;> decide +kernel
  exact List.all_eq_true.mp ok a (List.mem_range.mpr ha)

theorem flatLayout (bb : b=4 ∨ b=5) (inside : (e,a,d) ∈ finalCases b) :
    decode e ∈ layouts b := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp inside
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨v,_,eq⟩ := List.mem_map.mp h
  have same : i=e := congrArg Prod.fst eq
  exact same ▸ kept_ok bb hi

theorem flatChart (bb : b=4 ∨ b=5) (lay : m ∈ layouts b)
    (pair : Pair G s c r i j k m a d) :
    Realises G s c r i j k m (flatX m a) (flatY m d) := by
  obtain ⟨h,root,xx,yy,tt⟩ := which.mp lay
  have len := h.2.2.2.1
  have perm := orderOK tt (.inl h.2.2.1) ⟨m.root,root⟩
  obtain ⟨f,g,w,p,x,y⟩ := pair.charts
  refine ofNames p (perm ⟨0,by decide⟩).1 (perm ⟨1,by decide⟩).1 ?_ ?_ x y
  · rw [h.1]
    exact validStem xx (by omega) pair.x
  rw [h.2.1]
  exact validStem yy (by omega) pair.y

def Flat (b : Nat) : Prop :=
  ∀ e a d, (e,a,d) ∈ finalCases b →
    ∀ nz nw, nz ≤ 14 → (b = 4 → nz = 14 ∧ nw = 14) →
    ∀ E, ¬View E (decode e) (flatX (decode e) a) (flatY (decode e) d) nz nw

theorem flat (bb : b=4 ∨ b=5) (test : Flat b) : Orbit.Excluded b := by
  intro e a d h G s c r i j k low more pair
  obtain ⟨E,p⟩ := numbered (flatChart bb (flatLayout bb h) pair)
  exact test e a d h _ _ low more E p

end Schur.Join.Board
