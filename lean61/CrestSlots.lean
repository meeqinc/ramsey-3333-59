import CrestJoin
import CrestModel

/-! The only identifications are the two five-point intersections
already used to define the slot numbers. -/
namespace Schur.Crest.Plotted
open Wing PentStar
variable {E : Edges} {V : List Nat} {z r i j : Nat}
  {u : Triple} {w : Nat → Nat} (a : Plotted E V z r u w)
include a

theorem inFirst (l : 16≤i) (h : i<27) :
    w i∈rightArm E V r ∧ w i∉leftArm E V z := by
  obtain ⟨s,o,e⟩ := inX u.p l h
  rw [←e]
  exact ⟨a.first.tile.member _ s,a.first.out s o⟩

theorem inSecond (l : 27≤i) (h : i<38) :
    w i∈nbr E V r 2 ∧ w i∉leftArm E V z := by
  obtain ⟨s,o,e⟩ := inY u.q l h
  rw [←e,←otherRight,←sameLeft E V z]
  exact ⟨a.second.tile.member _ s,a.second.out s o⟩

theorem afterFirst (l : 16≤i) (h : i<45) : w i∉leftArm E V z := by
  by_cases u : i<27
  · exact (a.inFirst l u).2
  by_cases v : i<38
  · exact (a.inSecond (by omega) v).2
  intro p
  obtain ⟨_,ne,b⟩ := (nbr_mem a.base.side.good).mp p
  exact short a.base.side.good a.base.side.rowMem 1 z
    (Charge.reverseNbr a.base.side.good a.base.side.centre a.base.side.row)
    _ (a.tail.member _ (by omega) h) (Ne.symm ne) b

theorem member (h : i<45) : w i ∈ V := by
  by_cases s : i<16
  · exact vertices a.base.side.good z 1 (a.main.member i s)
  by_cases t : i<27
  · exact vertices a.base.side.good r 0 (a.inFirst (by omega) t).1
  by_cases v : i<38
  · exact vertices a.base.side.good r 2 (a.inSecond (by omega) v).1
  exact vertices a.base.side.good r 1 (a.tail.member _ (by omega) h)

theorem atRow (l : 16≤i) (h : i<38) : E r (w i)=block i := by
  unfold block
  split
  · rename_i b
    exact ((nbr_mem a.base.side.good).mp (a.inFirst l b).1).2.2
  exact ((nbr_mem a.base.side.good).mp (a.inSecond (by omega) h).1).2.2

theorem tailRow (l : 38≤i) (h : i<45) : E r (w i)=1 :=
  ((nbr_mem a.base.side.good).mp (a.tail.member i l h)).2.2

theorem distinct (ij : i<j) (hj : j<45) : w i≠w j := by
  by_cases hi : i<16
  · by_cases b : j<16
    · exact a.main.inj _ _ hi b (Nat.ne_of_lt ij)
    exact fun e => a.afterFirst (by omega) hj (e ▸ a.main.member i hi)
  by_cases b : 38≤i
  · exact a.tail.distinct _ _ b ij hj
  by_cases c : 38≤j
  · intro e
    have h := a.atRow (by omega : 16≤i) (by omega)
    rw [e,a.tailRow c hj,block] at h
    split at h <;> contradiction
  by_cases m : i<27
  · by_cases n : j<27
    · obtain ⟨li,_,ei⟩ := inX u.p (by omega) m
      obtain ⟨lj,_,ej⟩ := inX u.p (by omega) n
      have ne : revertX i ≠ revertX j := by
        intro t
        rw [t,ej] at ei
        omega
      rw [←ei,←ej]
      exact a.first.tile.inj _ _ li lj ne
    intro e
    have q := ((nbr_mem a.base.side.good).mp (a.inFirst (by omega) m).1).2.2
    have p := ((nbr_mem a.base.side.good).mp
      (a.inSecond (by omega : 27≤j) (by omega)).1).2.2
    rw [e,p] at q
    contradiction
  obtain ⟨li,_,ei⟩ := inY u.q (by omega : 27≤i) (by omega)
  obtain ⟨lj,_,ej⟩ := inY u.q (by omega : 27≤j) (by omega)
  have ne : revertY i ≠ revertY j := by
    intro t
    rw [t,ej] at ei
    omega
  rw [←ei,←ej]
  exact a.second.tile.inj _ _ li lj ne

end Schur.Crest.Plotted
