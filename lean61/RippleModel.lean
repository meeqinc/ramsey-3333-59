import RippleInput
import AxisLaws

/-! Semantics of the two complete charts, now including the outside
centre numbered 27. Full charts use all their five-point rules. -/
namespace Schur.Ripple
open Wing Span Axis BitProof
variable {q : Window} {E : Edges} {H : Nat → Nat → Prop} {D : Nat → Prop}
  {a b i c : Nat}

structure Board (q : Window) (E : Edges) (H : Nat → Nat → Prop)
    : Prop where
  symm : ∀ a b, a<28 → b<28 → E a b = E b a
  uses : ∀ a b, a<28 → b<28 → a≠b → E a b < 4
  free : ∀ a b c, a<28 → b<28 → c<28 → a≠b → b≠c → a≠c →
    E a b = E a c → E b c ≠ E a b
  chart : ∀ s a b, a<16 → b<16 → a≠b →
    E (q.vertex s a) (q.vertex s b) = useColour s (Sixteen.paint (q.chart s) a b) ∧
    useColour s (Sixteen.paint (q.chart s) a b) < 4
  zero : ∀ a, 16≤a → a<27 → E 0 a = 0
  border : ∀ a, 16≤a → a<27 → E 27 a ≠ 1
  forces : ∀ s a y i, a<16 → outer s y → i<3 →
    H (q.vertex s a) (useColour s i) → E (q.vertex s a) y = useColour s i →
    (q.five s a i).length = 5 ∧
    ((fiber (E y) (omitColour s) (q.five s a i)).length = 2 ∨
     (fiber (E y) (omitColour s) (q.five s a i)).length = 5)

namespace Board
variable (g : Board q E H)
include g

theorem edgeVote (ha : a<28) (hb : b<28) (hi : i<4) :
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

theorem colour (ha : a<28) (hb : b<28) (hi : i<4) (h : E a b = i) :
    Holds (assigned E H D) (has a b i) := yes ((g.edgeVote ha hb hi).mpr h)

theorem excluded (ha : a<28) (hb : b<28) (hi : i<4) (h : E a b ≠ i) :
    Holds (assigned E H D) (off a b i) := no (fun e => h ((g.edgeVote ha hb hi).mp e))

theorem insideOK (s : Bool) (a b : Nat) : Holds (assigned E H D) (q.inside s a b) := by
  unfold Window.inside
  split
  · rename_i h
    obtain ⟨ha,hb,ne⟩ := h
    obtain ⟨e,l⟩ := g.chart s a b ha hb ne
    exact g.colour (Nat.lt_succ_of_lt (q.lt s ha)) (Nat.lt_succ_of_lt (q.lt s hb)) l e
  exact always _

theorem fenceOK (s : Bool) (a y i u w : Nat) :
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
            exact g.edgeVote (Nat.lt_succ_of_lt h₂) (Nat.lt_succ_of_lt (q.lt s lt)) h₄) u w h
        have b := g.forces s a y i ha hy hi p m
        unfold fiber at b r
        omega
      exact left (right _ (g.excluded (Nat.lt_succ_of_lt h₁) (Nat.lt_succ_of_lt h₂) h₃ m)) _
    exact left (left (no (fun t => p ((highVote E H D h₁ h₃).mp t))) _) _
  exact always _

end Board

end Schur.Ripple
