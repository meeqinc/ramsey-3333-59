import AxisInput

/-! The new panel reuses the five-point rules. Only a specified pair
of colours is tested at each exterior or shared point of a full panel.
The short panel has no pair condition on its exterior. -/
namespace Schur.Fan
open BitProof Wing Span Axis

def chosen (m a b c : Nat) : Bool :=
  if m=3 then decide (a<16 ∧ b≠1 ∧ c≠1)
  else decide ((1≤a ∧ a≤5 ∧ b=2 ∧ c=3) ∨
               (6≤a ∧ a≤10 ∧ b=0 ∧ c=3) ∨
               (11≤a ∧ a≤15 ∧ b=0 ∧ c=2) ∨
               (17≤a ∧ a≤21 ∧ b=1 ∧ c=3) ∨
               (22≤a ∧ a≤26 ∧ b=1 ∧ c=2))

def clause (q : Window) (m k a b c d e f : Nat) : Nat :=
  match k with
  | 1 | 2 | 4 | 5 => base q k a b c d e f
  | 8 => if chosen m a b c ∧ a<27 ∧ b<4 ∧ c<4 ∧ b≠c then
            pos (strong a b) ||| pos (strong a c) else BitProof.any
  | 3 => guard m [a,b,c] (base q 3 a b c d e f)
  | 6 => guard m [a] (base q 6 a b c d e f)
  | 7 => if a<32 ∧ b<3 ∧ c<16 ∧ d<16 ∧ c≠d then
           neg (aux (sign a b c)) ||| neg (aux (sign a b d)) else BitProof.any
  | 9 => if m=3 ∧ a<16 ∧ 16≤b ∧ b<27 ∧ c<4 ∧ c≠1 then
           guard m [b] (pos (strong a c) ||| (off a b 1 ||| pos (strong b 1)))
         else BitProof.any
  | 10 => guard m [b] (q.fence false a b c d e)
  | 11 => guard m (q.vertex true a :: q.five true a c) (q.fence true a b c d e)
  | 12 => voteAxis q (rightSide a) m a (b%4) c d e f (b/4) false
  | 13 => voteAxis q (rightSide a) m a (b%4) c d e f (b/4) true
  | 14 => if m=3 ∧ 16≤a ∧ a<27 ∧ 16≤b ∧ b<27 ∧ a≠b then
            neg (aux a) ||| neg (aux b) else BitProof.any
  | 15 => if m=3 ∧ 16≤a ∧ a<27 ∧ 16≤b ∧ b<27 ∧ a≠b ∧
                1≤c ∧ c<4 ∧ 1≤d ∧ d<4 ∧ 1≤e ∧ e<4 ∧ c≠d ∧ c≠e ∧ d≠e then
             guard m [a,b] (off a b c ||| (pos (strong a d) |||
               (pos (strong a e) ||| pos (strong b c))))
           else BitProof.any
  | _ => BitProof.any

def panel (q : Window) (m : Nat) := Span.read (clause q m)
def refuted (q : Window) (m : Nat) := ¬∃ v, ∀ i, Holds v (panel q m i)
end Schur.Fan

