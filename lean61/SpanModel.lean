import SpanInput
import WingModel

/-! A possible colouring of the overlapping charts. Guards mention the
missing vertex only in mode 3, for the 15-vertex second side. -/
namespace Schur.Span
open Wing BitProof
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop}
  {a b i m c : Nat} {L : List Nat}

def absent (m : Nat) (D : Nat → Prop) (a : Nat) := m=3 ∧ 16≤a ∧ D a
def here (m : Nat) (D : Nat → Prop) (L : List Nat) := ∀ z ∈ L, ¬absent m D z

def assigned (E : Edges) (H : Nat → Nat → Prop) (D : Nat → Prop) (n : Nat) : Prop :=
  if n<3248 then vote E H n else D (n-3248)

theorem highVote (E : Edges) (H : Nat → Nat → Prop) (D : Nat → Prop)
    (ha : a<27) (hi : i<4) : assigned E H D (strong a i) ↔ H a i := by
  rw [assigned,ite_eq_left (by unfold strong;omega)]
  exact isStrong E H hi

theorem markVote (E : Edges) (H : Nat → Nat → Prop) (D : Nat → Prop) (a : Nat) :
    assigned E H D (aux a) ↔ D a := by
  rw [assigned,ite_eq_right (by unfold aux;omega)]
  simp [aux]

theorem checkGuard (h : here m D L → Holds (assigned E H D) c) :
    Holds (assigned E H D) (guard m L c) := by
  unfold guard
  by_cases p : here m D L
  · split
    · exact left (h p) _
    exact h p
  have z : ∃ x ∈ L, absent m D x := by
    apply Classical.byContradiction
    exact fun none => p (fun x hx off => none ⟨x,hx,off⟩)
  obtain ⟨x,hx,rfl,l,yesx⟩ := z
  rw [ite_eq_left rfl]
  exact right _ (someOn_mem (List.mem_filter.mpr ⟨hx,decide_eq_true l⟩)
    (yes ((markVote E H D x).mpr yesx)))

def relevant (q : Window) (s : Bool) (a y i : Nat) :=
  if s then q.vertex true a :: q.five true a i else [y]

structure Strip (q : Window) (m : Nat) (E : Edges) (H : Nat → Nat → Prop)
    (D : Nat → Prop) : Prop where
  symm : ∀ a b, a<27 → b<27 → E a b = E b a
  uses : ∀ a b, a<27 → b<27 → a≠b → E a b < 4
  free : ∀ a b c, a<27 → b<27 → c<27 → a≠b → b≠c → a≠c →
    here m D [a,b,c] → E a b = E a c → E b c ≠ E a b
  chart : ∀ s a b, a<16 → b<16 → a≠b →
    E (q.vertex s a) (q.vertex s b) = useColour s (Sixteen.paint (q.chart s) a b) ∧
    useColour s (Sixteen.paint (q.chart s) a b) < 4
  zero : ∀ a, 16≤a → a<27 → here m D [a] → E 0 a = 0
  high : ∀ a b c, a<27 → b<4 → c<4 → b≠c → H a b ∨ H a c
  forces : ∀ s a y i, a<16 → outer s y → i<3 →
    here m D (relevant q s a y i) →
    H (q.vertex s a) (useColour s i) → E (q.vertex s a) y = useColour s i →
    (q.five s a i).length = 5 ∧
    ((fiber (E y) (omitColour s) (q.five s a i)).length = 2 ∨
     (fiber (E y) (omitColour s) (q.five s a i)).length = 5)

structure Extras (q : Window) (m : Nat) (E : Edges) (H : Nat → Nat → Prop)
    (D : Nat → Prop) : Prop where
  selected : m=1 → ∀ a, 11≤a → a<16 → D a → H a 0 ∧ H a 3
  inFive : m=1 → ∃ x, 1≤x ∧ x≤5 ∧ H x 2
  inLast : m=1 → ∃ x, 11≤x ∧ x<16 ∧ D x
  width : m=1 → ∀ a, 11≤a → a<16 → H a 3 → E 0 a=3 →
    4 ≤ (fiber (fun j => E a (q.vertex true j)) 3 (List.range 16)).length
  witness : m=2 → ∃ a, 6≤a ∧ a<16 ∧ H a 0
  dense : m=2 → ∀ a b, 17≤a → a<27 → 17≤b → b<27 → a≠b → H a 1 ∨ H b 1
  allHigh : m=3 → ∀ a b, a<27 → b<4 → H a b
  atMost : m=3 → ∀ a b, 16≤a → a<27 → 16≤b → b<27 → a≠b → D a → ¬D b

namespace Strip
variable (g : Strip q m E H D)
include g

theorem edgeVote (ha : a<27) (hb : b<27) (hi : i<4) :
    assigned E H D (Wing.edge a b i) ↔ E a b = i := by
  rw [assigned,ite_eq_left (by unfold Wing.edge;omega)]
  unfold vote Wing.edge
  have t : E (min a b) (max a b) = E a b := by
    rcases Nat.le_total a b with h|h
    · rw [Nat.min_eq_left h,Nat.max_eq_right h]
    rw [Nat.min_eq_right h,Nat.max_eq_left h,g.symm b a hb ha]
  rw [ite_eq_left (by omega),show (4*(28*min a b+max a b)+i)/4=28*min a b+max a b by omega,
    show (4*(28*min a b+max a b)+i)%4=i by omega,
    show (28*min a b + max a b)/28 = min a b by omega,
    show (28*min a b + max a b)%28 = max a b by omega,t]

theorem colour (ha : a<27) (hb : b<27) (hi : i<4) (h : E a b = i) :
    Holds (assigned E H D) (has a b i) := yes ((g.edgeVote ha hb hi).mpr h)

theorem excluded (ha : a<27) (hb : b<27) (hi : i<4) (h : E a b ≠ i) :
    Holds (assigned E H D) (off a b i) := no (fun e => h ((g.edgeVote ha hb hi).mp e))

end Strip
end Schur.Span
