import SpanPlace

namespace Schur.Span
open DoubleHit Wing PentStar
open Sixteen (paint)
variable {E F : Edges} {V : List Nat} {z r a b x : Nat} {q : Window} {w : Nat → Nat}

def side (E : Edges) (V : List Nat) (z r : Nat) (s : Bool) :=
  if s then large E V z r else leftArm E V z

def flag (w : Nat → Nat) (z a : Nat) := w a=z

namespace Frame
variable (c : Frame E F V z r q w)
include c

theorem line (s : Bool) :
    Tile F (side E V z r s) s (q.chart s) (fun i => w (q.vertex s i)) := by
  cases s
  · exact c.left
  exact c.right

theorem small (s : Bool) : Good F (side E V z r s) (colours.erase (omitColour s)) := by
  cases s
  · exact c.gl
  exact c.gr

theorem inAmbient (s : Bool) : side E V z r s ⊆ V := by
  cases s
  · exact vertices c.good z 1
  exact fun _ h => c.inV h

theorem names (s : Bool) :
    ((List.range 16).map (w ∘ q.vertex s)).Perm (side E V z r s) := by
  apply tileNames (c.line s) (c.small s).vertices
  cases s
  · exact c.aLen
  exact c.bLen

theorem fives (s : Bool) (ha : a<16) (i : Nat) :
    ((q.five s a i).map w).Perm
      (hit F (useColour s i) (w (q.vertex s a)) (side E V z r s)) := by
  rw [Window.five,List.map_map,hit]
  apply List.Perm.trans _ ((c.names s).filter _)
  rw [List.filter_map]
  apply List.Perm.of_eq
  apply congrArg (List.map _)
  apply List.filter_congr
  intro x hx
  have l := List.mem_range.mp hx
  by_cases e : a=x
  · subst x;simp
  have ne : w (q.vertex s a) ≠ w (q.vertex s x) := (c.line s).inj _ _ ha l e
  have col : F (w (q.vertex s a)) (w (q.vertex s x)) = useColour s (paint (q.chart s) a x) :=
    ((c.line s).col _ _ ha l e).1
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp,ne,col,Ne.symm e,useInject]

theorem rightPart (h : 16≤a) (l : a<27) : w a ∈ large E V z r := by
  obtain ⟨u,_,e⟩ := backInfo q h l
  have b : w (q.vertex true (back a)) ∈ large E V z r := c.right.member _ u
  rwa [e] at b

theorem outside (s : Bool) (hy : outer s a) : w a ∉ side E V z r s := by
  cases s
  · change 16≤a ∧ a<27 at hy
    exact c.out a hy.1 hy.2
  change 6≤a ∧ a<16 at hy
  intro m
  have e := ((c.shared (c.left.member a hy.2)).mp m).2
  rw [←c.at0] at e
  have := (c.left.atRoot (by omega) hy.2).mp e
  omega

theorem member (h : a<27) : w a ∈ V := by
  by_cases l : a<16
  · exact vertices c.good z 1 (c.left.member a l)
  exact c.inV (c.rightPart (by omega) h)

theorem distinct (ha : a<27) (hb : b<27) (ab : a<b) : w a ≠ w b := by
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

theorem separate (ha : a<27) (hb : b<27) (ab : a ≠ b) : w a ≠ w b := by
  rcases Nat.lt_or_gt_of_ne ab with h|h
  · exact c.distinct ha hb h
  exact Ne.symm (c.distinct hb ha h)

theorem live (l : ¬absent 3 (flag w z) a) : w a≠z := by
  by_cases small : a<16
  · exact c.notZ (c.left.member _ small)
  exact fun e => l ⟨rfl,by omega,e⟩

end Frame
end Schur.Span
