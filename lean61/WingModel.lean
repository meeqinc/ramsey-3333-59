import WingInput

/-! Interface between a concrete pair of charts and the resolution
calculation. The colouring and the high-degree predicate may be
evaluated on arbitrary integers. Only the indicated slots are used. -/
namespace Schur.Wing
open BitProof

structure View (q : Window) (E : Edges) (H : Nat → Nat → Prop) : Prop where
  symm : ∀ a b, a<28 → b<28 → E a b = E b a
  uses : ∀ a b, a<28 → b<28 → a≠b → E a b < 4
  free : ∀ a b c, a<27 → b<27 → c<27 → a≠b → b≠c → a≠c →
    E a b = E a c → E b c ≠ E a b
  chart : ∀ s a b, a<16 → b<16 → a≠b →
    E (q.vertex s a) (q.vertex s b) = useColour s (Sixteen.paint (q.chart s) a b) ∧
    useColour s (Sixteen.paint (q.chart s) a b) < 4
  zero : ∀ a, 16≤a → a<27 → E 0 a = 0
  outermost : ∀ a, 16≤a → a<27 → E 27 a ≠ 1
  high : ∀ a b c, a<27 → b<4 → c<4 → b≠c → H a b ∨ H a c
  witness : ∃ a, 6≤a ∧ a<16 ∧ H a 0
  forces : ∀ s a y i, a<16 → outer s y → i<3 →
    H (q.vertex s a) (useColour s i) → E (q.vertex s a) y = useColour s i →
    (q.five s a i).length = 5 ∧
    ((fiber (E y) (omitColour s) (q.five s a i)).length = 2 ∨
     (fiber (E y) (omitColour s) (q.five s a i)).length = 5)
  width : ∀ x m, 16≤x → x<27 → m<4 → m≠1 → ¬ H x 1 → E 27 x = m →
    (fiber (E x) m (List.range 16)).length = 5

def vote (E : Edges) (H : Nat → Nat → Prop) (n : Nat) :=
  if n/4 < 784 then E (n/4/28) (n/4%28) = n%4
  else H (n/4-784) (n%4)

variable {q : Window} {E : Edges} {H : Nat → Nat → Prop}
variable {v : Nat → Prop} {a b i x y m : Nat}
theorem Window.lt (q : Window) (s : Bool) (h : a<16) : q.vertex s a < 27 := by
  unfold Window.vertex
  split
  · split
    · decide
    split <;> omega
  omega

theorem useSmall (s : Bool) (h : i<3) : useColour s i<4 := by
  unfold useColour; split <;> omega

theorem someOn_mem {L : List Nat} {f : Nat → Nat} (h : x ∈ L)
    (p : Holds v (f x)) : Holds v (someOn L f) := by
  induction L with
  | nil => contradiction
  | cons a r ih =>
    rw [someOn]
    rcases List.mem_cons.mp h with e|e
    · subst x;exact left p _
    exact right _ (ih e)

theorem isStrong (E : Edges) (H : Nat → Nat → Prop) (h : i<4) :
    vote E H (strong x i) ↔ H x i := by
  unfold vote strong
  rw [ite_eq_right (by omega),show (4*(784+x)+i)/4-784=x by omega,
    show (4*(784+x)+i)%4=i by omega]

theorem patternRange (L : List Nat) (f : Nat → Nat) (E : Nat → Nat) (k : Nat)
    (eq : ∀ z ∈ L, v (f z) ↔ E z = k) (u w : Nat)
    (h : ¬Holds v (pattern L f u w)) :
    weight L.length u ≤ (fiber E k L).length ∧
    weight L.length w + (fiber E k L).length ≤ L.length := by
  induction L generalizing u w with
  | nil => simp [weight,fiber]
  | cons a r ih =>
    rw [pattern] at h
    have t := ih (fun z hz => eq z (List.mem_cons_of_mem _ hz))
      (u/2) (w/2) (fun q => h (right _ q))
    have e := eq a (by simp)
    rw [List.length_cons,weight,weight]
    unfold fiber at t ⊢
    by_cases b : E a = k
    · have m : w%2 ≠ 1 := by
        intro d
        rw [ite_eq_left d] at h
        exact h (left (right _ (yes (e.mpr b))) _)
      simp only [List.filter_cons,beq_iff_eq,b,ite_true,List.length_cons]
      omega
    have m : u%2 ≠ 1 := by
      intro d
      rw [ite_eq_left d] at h
      exact h (left (left (no (fun r => b (e.mp r))) _) _)
    simp only [List.filter_cons,beq_iff_eq,b,ite_false]
    omega

namespace View
variable (g : View q E H)
include g

theorem isEdge (ha : a<28) (hb : b<28) (hi : i<4) :
    vote E H (edge a b i) ↔ E a b = i := by
  unfold vote edge
  have t : E (min a b) (max a b) = E a b := by
    rcases Nat.le_total a b with h|h
    · rw [Nat.min_eq_left h,Nat.max_eq_right h]
    rw [Nat.min_eq_right h,Nat.max_eq_left h,g.symm b a hb ha]
  rw [ite_eq_left (by omega),show (4*(28*min a b+max a b)+i)/4=28*min a b+max a b by omega,
    show (4*(28*min a b+max a b)+i)%4=i by omega,
    show (28*min a b + max a b)/28 = min a b by omega,
    show (28*min a b + max a b)%28 = max a b by omega,t]

theorem colour (ha : a<28) (hb : b<28) (hi : i<4) (h : E a b = i) :
    Holds (vote E H) (has a b i) := yes ((g.isEdge ha hb hi).mpr h)

theorem excluded (ha : a<28) (hb : b<28) (hi : i<4) (h : E a b ≠ i) :
    Holds (vote E H) (off a b i) := no (fun e => h ((g.isEdge ha hb hi).mp e))

end View
end Schur.Wing
