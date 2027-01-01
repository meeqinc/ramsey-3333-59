import BitProof
import SixteenTree

/-! Two sixteen-vertex charts, one five-vertex intersection. Indices
0,...,15 belong to T. Indices 16,...,26 and 1,...,5 belong to X.
The omitted colours are 1 on T and 0 on X. The two centres are 27
and 0. Unused keys always return a tautology. -/
namespace Schur.Wing
open BitProof
open Sixteen (paint)

structure Window where
  t : Nat
  x : Nat
  turn : Nat
deriving Repr

def Window.chart (q : Window) (side : Bool) := if side then q.x else q.t
def Window.vertex (q : Window) (side : Bool) (a : Nat) :=
  if side then
    if a=0 then 16 else if a≤5 then (a-1+q.turn)%5+1 else a+11
  else a
def omitColour (side : Bool) := if side then 0 else 1
def useColour (side : Bool) (i : Nat) := if side || i != 0 then i+1 else 0
def outer (side : Bool) (y : Nat) : Prop :=
  if side then 6≤y ∧ y<16 else 16≤y ∧ y<27
instance (s : Bool) (y : Nat) : Decidable (outer s y) := by unfold outer; split <;> infer_instance

def edge (a b i : Nat) := 4*(28*min a b + max a b) + i
def strong (a i : Nat) := 4*(784+a) + i
def has (a b i : Nat) := pos (edge a b i)
def off (a b i : Nat) := neg (edge a b i)

def someOn : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | a::r, f => f a ||| someOn r f

def pattern : List Nat → (Nat → Nat) → Nat → Nat → Nat
  | [], _, _, _ => 0
  | a::r, f, u, w =>
    (if u%2 = 1 then neg (f a) else 0) |||
    (if w%2 = 1 then pos (f a) else 0) |||
    pattern r f (u/2) (w/2)

def weight : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, u => u%2 + weight n (u/2)

def Window.five (q : Window) (side : Bool) (a i : Nat) :=
  ((List.range 16).filter fun z => z != a && paint (q.chart side) a z == i).map (q.vertex side)

def Window.inside (q : Window) (side : Bool) (a b : Nat) :=
  if a<16 ∧ b<16 ∧ a≠b then
    has (q.vertex side a) (q.vertex side b) (useColour side (paint (q.chart side) a b))
  else BitProof.any

def Window.fence (q : Window) (side : Bool) (a y i u w : Nat) :=
  let x := q.vertex side a
  let m := useColour side i
  let l := q.five side a i
  if a<16 ∧ outer side y ∧ i<3 ∧
     (4 ≤ weight l.length w ∨ 3 ≤ weight l.length u) ∧ 1 ≤ weight l.length w then
    neg (strong x m) ||| off x y m |||
      pattern l (fun z => edge y z (omitColour side)) u w
  else BitProof.any

def wide (x m a b c d : Nat) :=
  if 16 ≤ x ∧ x<27 ∧ m<4 ∧ m≠1 then
    pos (strong x 1) ||| off 27 x m |||
      someOn ((List.range 16).filter fun z => !( [a,b,c,d].contains z)) (fun z => has x z m)
  else BitProof.any

def base (q : Window) (kind a b c d e f : Nat) : Nat :=
  match kind with
  | 1 => if a<27 ∧ b<27 ∧ a≠b then
      has a b 0 ||| has a b 1 ||| has a b 2 ||| has a b 3 else BitProof.any
  | 2 => if a<27 ∧ b<27 ∧ a≠b ∧ c<4 ∧ d<4 ∧ c≠d then
      off a b c ||| off a b d else BitProof.any
  | 3 => if a<27 ∧ b<27 ∧ c<27 ∧ a≠b ∧ b≠c ∧ a≠c ∧ d<4 then
      off a b d ||| off a c d ||| off b c d else BitProof.any
  | 4 => q.inside false a b
  | 5 => q.inside true a b
  | 6 => if 16≤a ∧ a<27 then has 0 a 0 else BitProof.any
  | 7 => if 16≤a ∧ a<27 then has 27 a 0 ||| has 27 a 2 ||| has 27 a 3 else BitProof.any
  | 8 => if a<27 ∧ b<4 ∧ c<4 ∧ b≠c then pos (strong a b) ||| pos (strong a c) else BitProof.any
  | 9 => someOn ((List.range 16).filter (6 ≤ ·)) (fun z => pos (strong z 0))
  | 10 => q.fence false a b c d e
  | 11 => q.fence true a b c d e
  | 12 => wide a b c d e f
  | _ => BitProof.any

def input (q : Window) (key : Nat) :=
  base q (key%16) ((key>>>4)%32) ((key>>>9)%32) ((key>>>14)%32)
    ((key>>>19)%32) ((key>>>24)%32) ((key>>>29)%32)

def Closed (q : Window) := ¬∃ v, ∀ i, Holds v (input q i)
end Schur.Wing
