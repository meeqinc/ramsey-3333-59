import MarkedAtlas

/-! Certificate of simultaneous coverage. A frame in the 16-sender
family may start with any pair of high chart types. With a 15-sender,
the first arm is full. All roots are necessary in the latter case. -/
namespace Schur.Join.Marked
open Sixteen

-- These accessors are definitionally equal to those in MarkedMaps.
-- This permits independent parallel kernel checks.
def poolSize (n t : Nat) :=
  if n=15 then Orbit.mult t else if t=U then 160 else 32

def poolItem (n t : Nat) (b : Bool) (h : Nat) :=
  if n=15 then (if b then reverse15 t else Orbit.mapsFor t) >>> (60*h)
  else (if b then reverse16 t else ordinary16 t) >>> (64*h)

def moveAt (n t : Nat) (b : Bool) (h : Nat) := slot (poolItem n t b h)
def sideType (j : Nat) := if j%2=0 then U else T
def sideSize (j : Nat) := if j<2 then 16 else 15
def encode (n t : Nat) := (if n=16 then 0 else 2) + (if t=U then 0 else 1)
def frame (a b c r : Nat) : Tables :=
  ⟨sideSize a,sideSize b,sideSize c,sideType a,sideType b,sideType c,r⟩
def code (m : Tables) :=
  256*encode m.nx m.X + 64*encode m.ny m.Y + 16*encode m.nt m.T + m.root
def unpack (e : Nat) := frame (e/256%4) (e/64%4) (e/16%4) (e%16)
def dest (h : Nat) := unpack (destinations h)

def layouts (n : Nat) :=
  (List.range (if n=16 then 4 else 2)).flatMap fun a =>
  (List.range 4).flatMap fun b =>
  (if n=16 then [0,1] else [2,3]).flatMap fun c =>
  (List.range (if n=16 then 1 else 15)).map (frame a b c)

def width (n t len : Nat) := if n=15 then Orbit.width t len else Full.width t len
def stem (n t len h : Nat) := if n=15 then Orbit.stem t len h else Full.stem t len h
def ax (m : Tables) := width m.nx m.X m.left.length
def ay (m : Tables) := width m.ny m.Y m.right.length
def sx (m : Tables) (a : Nat) := stem m.nx m.X m.left.length a
def sy (m : Tables) (d : Nat) := stem m.ny m.Y m.right.length d
def dx (h : Nat) := (List.range (dest h).left.length).map (slot (destinations h >>> 10))
def dy (h : Nat) := (List.range (dest h).right.length).map (slot (destinations h >>> 30))

def belongs (n h : Nat) := if n=16 then decide (h < 1596) else decide (1596 ≤ h ∧ h < 5918)
def step (m : Tables) (a d : Nat) :=
  (itinerary (code m) >>> (38*(a*ay m+d))) % 2^38
def label (z : Nat) := z%8192
def turn (z : Nat) := z.testBit 13
def mt (z : Nat) := (z >>> 14)%256
def mx (z : Nat) := (z >>> 22)%256
def my (z : Nat) := (z >>> 30)%256

def check (n t n' t' a : Nat) := n == n' && t == t' && decide (a < poolSize n t)
def arm (L W A B : List Nat) (z : Nat → Nat) (n t n' t' a : Nat) :=
  check n t n' t' a && Orbit.embeds L W (A.map z) (B.map (moveAt n t false a))

def route (m : Tables) (a d v : Nat) : Bool :=
  let h := label v
  let q := dest h
  let z := moveAt m.nt m.T (turn v) (mt v)
  belongs m.nt h && decide (q.root < q.nt) && check m.nt m.T q.nt q.T (mt v) && z q.root == m.root &&
    if turn v then
      arm (rightOrd m) (sy m d) q.left (dx h) z m.ny m.Y q.nx q.X (mx v) &&
      arm (leftOrd m) (sx m a) q.right (dy h) z m.nx m.X q.ny q.Y (my v)
    else
      arm (leftOrd m) (sx m a) q.left (dx h) z m.nx m.X q.nx q.X (mx v) &&
      arm (rightOrd m) (sy m d) q.right (dy h) z m.ny m.Y q.ny q.Y (my v)

def tile (m : Tables) := (List.range (ax m)).all fun a =>
  (List.range (ay m)).all fun d => route m a d (step m a d)
def count (n : Nat) := ((layouts n).map fun m => ax m * ay m).sum

end Schur.Join.Marked
