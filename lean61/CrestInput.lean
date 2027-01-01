import CrestWheel

/-! The three charts occupy 38 slots. Slot 38 is the outside centre.
The last six slots are in the 14-point neighbourhood of slot 0, three
joined to 38 in colour 0 and three in colour 2. -/
namespace Schur.Crest
open Wing BitProof Sixteen

def exchange (i : Nat) := if i=0 then 2 else if i=2 then 0 else i

structure Triple where
  t : Nat
  x : Nat
  y : Nat
  p : Nat
  q : Nat

def outside (s : Bool) := if s then 27 else 16
def link (s : Bool) (d i : Nat) :=
  if i=0 then outside s else if i≤5 then hook s d i else i+(outside s-5)

def block (a : Nat) := if a<27 then 0 else 2
def anchor (a : Nat) := if a<42 then 0 else 2

def beginAt (x : Nat) := x*(x-1)/2
def index (x y c : Nat) := 4*(beginAt (max x y)+min x y)+c
def onEdge (x y c : Nat) := BitProof.pos (index x y c)
def noEdge (x y c : Nat) := neg (index x y c)

def entry (u : Triple) (k x y z c : Nat) : Nat :=
  match k with
  | 1 => if x < 45 ∧ y < x then
      onEdge x y 0 ||| onEdge x y 1 ||| onEdge x y 2 ||| onEdge x y 3 else BitProof.any
  | 2 => if x < 45 ∧ y < x ∧ z < y ∧ c < 4 then
      noEdge x y c ||| noEdge x z c ||| noEdge y z c else BitProof.any
  | 3 => if x < y ∧ y < 16 then onEdge x y (useColour false (paint u.t x y))
    else BitProof.any
  | 4 => if x < y ∧ y < 16 then
      onEdge (link false u.p x) (link false u.p y) (useColour true (paint u.x x y))
    else BitProof.any
  | 5 => if x < y ∧ y < 16 then
      onEdge (link true u.q x) (link true u.q y) (exchange (useColour true (paint u.y x y)))
    else BitProof.any
  | 6 => if 16≤x ∧ x<38 then onEdge 0 x (block x) else BitProof.any
  | 7 => if x<16 then onEdge 38 x 1 else BitProof.any
  | 8 => if 39≤x ∧ x<45 then onEdge 0 x 1 else BitProof.any
  | 9 => if 39≤x ∧ x<45 then onEdge 38 x (anchor x) else BitProof.any
  | _ => BitProof.any

def input (u : Triple) (n : Nat) :=
  entry u (n%16) ((n/16)%64) ((n/1024)%64) ((n/65536)%64) ((n/4194304)%64)

def closed (u : Triple) := ¬ ∃ v, ∀ i, Holds v (input u i)

end Schur.Crest
