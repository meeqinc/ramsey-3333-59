import WingRoots

/-! The 28 labels denote distinct vertices. Either chart can be
regarded as an entire neighbourhood and the other wing is outside. -/
namespace Schur.Wing
open PentStar
variable {E : Edges} {V : List Nat} {z r a b i : Nat} {q : Window} {w : Nat → Nat}

def origin (z r : Nat) (s : Bool) := if s then r else z
abbrev group (E : Edges) (V : List Nat) (z r : Nat) (s : Bool) :=
  nbr E V (origin z r s) (omitColour s)
def onBoard (E : Edges) (w : Nat → Nat) : Edges := fun a b => E (w a) (w b)
def enough (E : Edges) (V : List Nat) (w : Nat → Nat) (a i : Nat) :=
  15 ≤ deg E V i (w a)

namespace Canvas
variable (c : Canvas E V z r q w)
include c

theorem line (s : Bool) :
    Tile E (group E V z r s) s (q.chart s) (fun a => w (q.vertex s a)) := by
  cases s
  · exact c.left
  exact c.right

theorem groupSize (s : Bool) : (group E V z r s).length = 16 := by
  cases s
  · exact c.leftLen
  exact c.rightLen

theorem centreOf (s : Bool) : origin z r s ∈ V := by
  cases s
  · exact c.centre
  exact c.rowMem

theorem rightPart (h : 16≤a) (l : a<27) : w a ∈ rightArm E V r := by
  obtain ⟨u,_,e⟩ := backInfo q h l
  have b : w (q.vertex true (back a)) ∈ rightArm E V r := c.right.member _ u
  rwa [e] at b

theorem leftPart (h : 6≤a) (l : a<16) : w a ∉ rightArm E V r := by
  intro m
  have e := ((nbr_mem c.good).mp m).2.2
  rw [←c.at0] at e
  have := (c.left.atRoot (by omega) l).mp e
  omega

theorem outside (s : Bool) (hy : outer s a) : w a ∉ group E V z r s := by
  cases s
  · change 16≤a ∧ a<27 at hy
    exact c.out _ hy.1 hy.2
  change 6≤a ∧ a<16 at hy
  exact c.leftPart hy.1 hy.2

theorem member (h : a<28) : w a ∈ V := by
  by_cases low : a<16
  · exact vertices c.good z 1 (c.left.member _ low)
  by_cases high : a<27
  · exact vertices c.good r 0 (c.rightPart (by omega) high)
  rw [show a=27 by omega,c.at27]
  exact c.centre

theorem noCentre (h : a<27) : w a ≠ z := by
  by_cases low : a<16
  · exact ((nbr_mem c.good).mp (c.left.member _ low)).2.1
  intro e
  exact c.centreOut (e ▸ c.rightPart (by omega) h)

theorem distinct (ha : a<28) (hb : b<28) (ab : a<b) : w a ≠ w b := by
  by_cases last : b=27
  · rw [last,c.at27]
    exact c.noCentre (by omega)
  by_cases low : b<16
  · exact c.left.inj _ _ (by omega) low (by omega)
  by_cases first : a<16
  · intro h
    exact c.out b (by omega) (by omega) (h ▸ c.left.member _ first)
  obtain ⟨i,_,p⟩ := backInfo q (by omega : 16≤a) (by omega)
  obtain ⟨j,_,t⟩ := backInfo q (by omega : 16≤b) (by omega)
  have diff : back a ≠ back b := fun eq =>
    Nat.ne_of_lt ab (p.symm.trans ((congrArg (q.vertex true) eq).trans t))
  have u : w (q.vertex true (back a)) ≠ w (q.vertex true (back b)) :=
    c.right.inj _ _ i j diff
  rwa [p,t] at u

theorem separate (ha : a<28) (hb : b<28) (ab : a ≠ b) : w a ≠ w b := by
  rcases Nat.lt_or_gt_of_ne ab with h|h
  · exact c.distinct ha hb h
  exact Ne.symm (c.distinct hb ha h)

theorem findRow {y : Nat} (hy : y ∈ leftArm E V z)
    (yr : y ≠ r) (off : E r y ≠ 0) :
    ∃ i, 6≤i ∧ i<16 ∧ w i = y := by
  obtain ⟨i,l,e⟩ := c.left.covers c.leftLen hy
  have nz : i ≠ 0 := fun z0 => yr (e.symm.trans ((congrArg w z0).trans c.at0))
  have o : ¬ i≤5 := fun h => off (by
    rw [←c.at0,←e]
    exact (c.left.atRoot (by omega) l).mpr h)
  exact ⟨i,by omega,l,e⟩

theorem outermost (h : 16≤a) (l : a<27) : onBoard E w 27 a ≠ 1 := by
  unfold onBoard
  rw [c.at27]
  intro e
  exact c.out a h l ((nbr_mem c.good).mpr ⟨c.member (by omega),c.noCentre l,e⟩)

end Canvas
end Schur.Wing
