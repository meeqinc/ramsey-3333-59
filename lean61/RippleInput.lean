import AxisInput

/-! Two full neighbourhoods, a marked pair, and a lower bound on
the number of marked common neighbours of *every* such oriented pair.
Only the first 27 auxiliary flags now mark the prescribed type. -/
namespace Schur.Ripple
open Wing Span Axis BitProof

def basic (q : Window) (k a b c d e f : Nat) : Nat :=
  match k with
  | 1 | 2 | 4 | 5 | 3 | 6 => base q k a b c d e f
  | 7 => if a<32 ∧ b<3 ∧ c<16 ∧ d<16 ∧ c≠d then
           neg (aux (sign a b c)) ||| neg (aux (sign a b d)) else BitProof.any
  | 10 => q.fence false a b c d e
  | 11 => q.fence true a b c d e
  | 12 => voteAxis q (rightSide a) 0 a (b%4) c d e f (b/4) false
  | 13 => voteAxis q (rightSide a) 0 a (b%4) c d e f (b/4) true
  | _ => BitProof.any

def meet (q : Window) (a : Nat) := q.five (rightSide a) (a%16) 0
def spot (q : Window) (a : Nat) := q.vertex (rightSide a) (a%16)
def top (x c : Nat) := pos (strong x c)
def broad (a c j d e f t : Nat) :=
  if 16≤a ∧ a<27 ∧ (j=2 ∨ j=3) ∧ (c=0 ∨ c=j) then
    top a 1 ||| (top a (5-j) ||| (off 27 a c |||
     someOn ((List.range 16).filter (fun z => ![d,e,f,t].contains z)) (fun z => has a z c)))
  else BitProof.any

def localClause (q : Window) (m k a b c d e f : Nat) : Nat :=
  match k with
  | 1 => if a<27 ∧ (b=2 ∨ b=3) then neg (aux a) ||| neg (strong a b) else BitProof.any
  | 2 => if a<27 then pos (aux a) ||| (top a 2 ||| top a 3) else BitProof.any
  | 3 => pos (aux 0)
  | 4 => if b<4 ∧ b≠omitColour (rightSide a) then
           top (spot q a) (omitColour (rightSide a)) ||| top (spot q a) b else BitProof.any
  | 5 => if (meet q a).length < weight (meet q a).length b + m then
           neg (aux (spot q a)) ||| pattern (meet q a) aux 0 b else BitProof.any
  | 6 => if a<27 ∧ b<27 ∧ a≠b ∧ c<4 ∧ d<4 ∧ e<4 ∧ f<4 ∧
             c≠d ∧ c≠e ∧ d≠e ∧ c≠f then
           off a b c ||| (top a d ||| (top a e ||| (top b c ||| top b f)))
         else BitProof.any
  | 7 => if m<4 ∧ m<weight (meet q 0).length a then pattern (meet q 0) aux a 0
         else BitProof.any
  | 8 => base q 7 a b c d e f
  | 9 => if a<27 ∧ b<27 ∧ a≠b ∧ c<4 then
            off 27 a c ||| (off 27 b c ||| off a b c) else BitProof.any
  | 10 => broad a (b%4) (b/4) c d e f
  | 11 => if 1≤a ∧ a<16 ∧ b<4 ∧ b≠0 ∧ c<4 ∧ c≠b then
           top a c ||| (off 0 a b ||| someOn
             ((List.range 16).filter fun z => ![d,e].contains z)
             (fun z => has a (q.vertex true z) b))
          else BitProof.any
  | _ => BitProof.any

def panel (q : Window) (m key : Nat) :=
  if key<17179869184 then Span.read (basic q) key else Span.read (localClause q m) key
def refuted (q : Window) (m : Nat) := ¬∃ v, ∀ i, Holds v (panel q m i)
end Schur.Ripple
