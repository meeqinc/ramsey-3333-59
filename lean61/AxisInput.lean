import SpanModel

/-! Clauses for a full overlap and a one-hole overlap. The special
slot is shared by all exterior vertices on the same five. -/
namespace Schur.Axis
open Wing Span BitProof
def sign (u i b : Nat) := 28 + u*48 + i*16 + b
def rightSide (u : Nat) := decide (16≤u)
def link (q : Window) (s : Bool) (a b : Nat) :=
  useColour s (Sixteen.paint (q.chart s) a b)

def voteAxis (q : Window) (s : Bool) (m u i b c d y col : Nat) (alt : Bool) :=
  let a := u%16
  let x := q.vertex s a
  let t := useColour s i
  let k := omitColour s
  if i<3 ∧ b<16 ∧ c<16 ∧ d<16 ∧ b≠c ∧ b≠d ∧ c≠d ∧
    outer s y ∧ col<4 ∧ col≠k ∧
    q.vertex s b ∈ q.five s a i ∧ q.vertex s c ∈ q.five s a i ∧
    q.vertex s d ∈ q.five s a i ∧ link q s b d≠link q s c d ∧
    (alt=true ↔ col=link q s b c) then
    guard m (relevant q s a y i)
      (neg (strong x t) ||| (off x y t |||
        (off y (q.vertex s b) k ||| (off y (q.vertex s c) k |||
         (off y (q.vertex s d) col |||
          (if alt then neg (aux (sign u i d)) else pos (aux (sign u i d))))))))
  else BitProof.any

def clause (q : Window) (m k a b c d e f : Nat) : Nat :=
  match k with
  | 1 | 2 | 4 | 5 | 8 => base q k a b c d e f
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
  | _ => BitProof.any

def panel (q : Window) (m : Nat) := Span.read (clause q m)
def refuted (q : Window) (m : Nat) := ¬∃ v, ∀ i, Holds v (panel q m i)
end Schur.Axis
