import FanInput
import AxisLaws

/-! Semantics of the panel, separating the required pair comparisons
from the extra propagation at a real point of the shorter chart. -/
namespace Schur.Fan
open Wing Span Axis BitProof
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop}
  {a b i m c : Nat}

structure Board (q : Window) (m : Nat) (E : Edges) (H : Nat → Nat → Prop)
    (D : Nat → Prop) : Prop where
  symm : ∀ a b, a<27 → b<27 → E a b = E b a
  uses : ∀ a b, a<27 → b<27 → a≠b → E a b < 4
  free : ∀ a b c, a<27 → b<27 → c<27 → a≠b → b≠c → a≠c →
    here m D [a,b,c] → E a b = E a c → E b c ≠ E a b
  chart : ∀ s a b, a<16 → b<16 → a≠b →
    E (q.vertex s a) (q.vertex s b) = useColour s (Sixteen.paint (q.chart s) a b) ∧
    useColour s (Sixteen.paint (q.chart s) a b) < 4
  zero : ∀ a, 16≤a → a<27 → here m D [a] → E 0 a = 0
  high : ∀ a b c, chosen m a b c → a<27 → b<4 → c<4 → b≠c → H a b ∨ H a c
  forces : ∀ s a y i, a<16 → outer s y → i<3 →
    here m D (relevant q s a y i) →
    H (q.vertex s a) (useColour s i) → E (q.vertex s a) y = useColour s i →
    (q.five s a i).length = 5 ∧
    ((fiber (E y) (omitColour s) (q.five s a i)).length = 2 ∨
     (fiber (E y) (omitColour s) (q.five s a i)).length = 5)

def Shield (m : Nat) (E : Edges) (H : Nat → Nat → Prop) (D : Nat → Prop) : Prop :=
  m=3 → ∀ a b c d e, 16≤a → a<27 → 16≤b → b<27 → a≠b →
    1≤c → c<4 → 1≤d → d<4 → 1≤e → e<4 → c≠d → c≠e → d≠e →
    here m D [a,b] → E a b=c → ¬H a d → ¬H a e → H b c

namespace Board
variable (g : Board q m E H D)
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

theorem insideOK (s : Bool) (a b : Nat) : Holds (assigned E H D) (q.inside s a b) := by
  unfold Window.inside
  split
  · rename_i h
    obtain ⟨ha,hb,ne⟩ := h
    obtain ⟨e,l⟩ := g.chart s a b ha hb ne
    exact g.colour (q.lt s ha) (q.lt s hb) l e
  exact always _

theorem fenceOK (s : Bool) (a y i u w : Nat) (hr : here m D (relevant q s a y i)) :
    Holds (assigned E H D) (q.fence s a y i u w) := by
  simp only [Window.fence]
  split
  · rename_i h
    obtain ⟨ha,hy,hi,d,e⟩ := h
    have h₁ := q.lt s ha
    have h₂ : y<27 := by unfold outer at hy; split at hy <;> omega
    have h₃ := useSmall s hi
    by_cases p : H (q.vertex s a) (useColour s i)
    · by_cases m : E (q.vertex s a) y = useColour s i
      · apply right
        apply Classical.byContradiction
        intro h
        have h₄ : omitColour s < 4 := by cases s <;> decide
        have r := patternRange (q.five s a i) (fun z => Wing.edge y z (omitColour s))
          (E y) (omitColour s) (by
            intro z hz
            obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hz
            have lt := List.mem_range.mp (List.mem_filter.mp hf).1
            exact g.edgeVote h₂ (q.lt s lt) h₄) u w h
        have b := g.forces s a y i ha hy hi hr p m
        unfold fiber at b r
        omega
      exact left (right _ (g.excluded (h₁) h₂ h₃ m)) _
    exact left (left (no (fun t => p ((highVote E H D h₁ h₃).mp t))) _) _
  exact always _

end Board
end Schur.Fan
