import WingInput

/-! Variants for overlapping charts. Modes 0,1,2 use complete charts.
Mode 3 permits one absent vertex in the second chart. Any clause about
a triangle or a five touching an absent vertex is then guarded. -/
namespace Schur.Span
open Wing BitProof
def aux (x : Nat) := 3248+x

def candidates (L : List Nat) := L.filter (fun z => decide (16≤z))

def guard (m : Nat) (L : List Nat) (c : Nat) :=
  if m=3 then c ||| someOn (candidates L) (fun z => pos (aux z)) else c

def near (q : Window) (a b c d : Nat) :=
  if 11≤a ∧ a<16 then
    neg (strong a 3) ||| off 0 a 3 |||
    someOn ((List.range 16).filter fun z => ![b,c,d].contains z)
      (fun z => has a (q.vertex true z) 3)
  else BitProof.any

def premise (q : Window) (m k a b c d e f : Nat) : Nat :=
  match k with
  | 1 | 2 | 4 | 5 | 8 => base q k a b c d e f
  | 3 => guard m [a,b,c] (base q 3 a b c d e f)
  | 6 => guard m [a] (base q 6 a b c d e f)
  | 7 =>
    if m=2 ∧ 17≤a ∧ a<27 ∧ 17≤b ∧ b<27 ∧ a≠b then
      pos (strong a 1) ||| pos (strong b 1)
    else if m=1 ∧ 11≤a ∧ a<16 ∧ (b=0 ∨ b=3) then neg (aux a) ||| pos (strong a b)
    else BitProof.any
  | 9 =>
    if m=2 then base q 9 a b c d e f
    else if m=1 then
      if a=0 then someOn [1,2,3,4,5] fun z => pos (strong z 2)
      else someOn [11,12,13,14,15] fun z => pos (aux z)
    else BitProof.any
  | 10 => guard m [b] (q.fence false a b c d e)
  | 11 => guard m (q.vertex true a :: q.five true a c) (q.fence true a b c d e)
  | 12 => if m=1 then near q a b c d else BitProof.any
  | 13 => if m=3 ∧ a<27 ∧ b<4 then pos (strong a b) else BitProof.any
  | 14 => if m=3 ∧ 16≤a ∧ a<27 ∧ 16≤b ∧ b<27 ∧ a≠b then
            neg (aux a) ||| neg (aux b) else BitProof.any
  | _ => BitProof.any

def read (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (key : Nat) :=
  f (key%16) ((key>>>4)%32) ((key>>>9)%32) ((key>>>14)%32)
    ((key>>>19)%32) ((key>>>24)%32) ((key>>>29)%32)
def panel (q : Window) (m : Nat) := read (premise q m)
def refuted (q : Window) (m : Nat) := ¬∃ v, ∀ i, Holds v (panel q m i)

namespace Labels

def hi (a i : Nat) := 4*a+i
def full (a i : Nat) := 64+4*a+i
def rule (t k a b c d e f : Nat) :=
  match k with
  | 1 => pos (full 0 0)
  | 2 => if a<16 ∧ b<3 ∧ c<3 ∧ b≠c then pos (hi a b) ||| pos (hi a c) else BitProof.any
  | 3 => if a<16 ∧ b<3 then neg (full a b) ||| pos (hi a b) else BitProof.any
  | 4 => if a<16 ∧ b<3 then pos (hi a b) |||
           someOn ((List.range 3).filter fun j => j != b) fun j => pos (full a j)
         else BitProof.any
  | 5 => if a<16 ∧ b<3 then someOn ((List.range 16).filter fun y => y != a)
           (fun y => pos (hi y b)) else BitProof.any
  | 6 =>
    if a<16 ∧ b<16 ∧ c<16 ∧ a≠b ∧ a≠c ∧ d<3 ∧ e<3 ∧ f<3 ∧
        d≠e ∧ d≠f ∧ e≠f ∧ Sixteen.paint t a b = d ∧ Sixteen.paint t a c = e then
      neg (full a d) ||| neg (hi c d) ||| neg (hi c e) ||| neg (hi b f)
    else BitProof.any
  | _ => BitProof.any

def formula (t : Nat) := read (rule t)
def closed (t : Nat) := ¬∃ v, ∀ i, Holds v (formula t i)

end Labels
end Schur.Span
