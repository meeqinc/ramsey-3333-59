import ContactDataY

/-! Two layers for each Y. First contract its directed pentagons by
colour-preserving maps of the 14 vertices. Next use the simultaneous
changes of the 16-vertex charts that preserve their overlap. -/
namespace Schur.Join.Contact
open Sixteen Fourteen Orbit
def D : List Nat := [6,8,10,7,9]

def raw (y : Nat) := each 14 (cycles (named y) 14)
def word (y a : Nat) : List Nat :=
  let p := baseWords y >>> (20*a)
  [slot p 0,slot p 1,slot p 2,slot p 3,slot p 4]

def shift (y p : Nat) :=
  if p=0 then id else slot (autWords y >>> (56*(p-1)))

def autOK (y p : Nat) : Bool :=
  let f := shift y p
  permTest 14 f && decide (∀ a b : Fin 14, a.val ≠ b.val →
    paint (named y) (f a.val) (f b.val) = paint (named y) a.val b.val)

def allAut (y : Nat) := (List.range (autCount y)).all fun k => autOK y (k+1)

def pick (y : Nat) : Nat → List (List Nat) → Bool
  | _, [] => true
  | v, a :: r => v%256 < baseCount y && (v >>> 8)%256 ≤ autCount y &&
       (word y (v%256)).map (shift y ((v >>> 8)%256)) == a && pick y (v >>> 16) r

def rootOK (e v : Nat) :=
  let x := slot (v >>> 64)
  let z := slot v
  z 0 == 0 && embeds L (origin e) (L.map z) ((origin e).map x) &&
    test (fx e) (v >>> 64) id && test (ft e) v id

def changesOK := indices.all fun e => (stabs e).all (rootOK e)

def way (e y a : Nat) :=
  let s := if e=0 then step0 y else if e=1 then step1 y else if e=2 then step2 y
    else if e=5 then step5 y else 0
  (s >>> (20*a))%1048576

def retained (e y a : Nat) := way e y a == 0

def checkMove (e y a v : Nat) :=
  let b := v%256
  let p := (v >>> 8)%256
  let j := v >>> 16
  let z := (stabs e)[j]?.getD 0
  b < baseCount y && retained e y b && p ≤ autCount y && j < (stabs e).length &&
    embeds D (word y a) (D.map (slot z)) ((word y b).map (shift y p))

def follows (e y a : Nat) := retained e y a || checkMove e y a (way e y a-1)

def pass (y : Nat) :=
  allAut y && pick y (retract y) (raw y) &&
    indices.all fun e => (List.range (baseCount y)).all (follows e y)

def sweep (start n : Nat) := (List.range n).all fun i => pass (start+i)

def atY (e y : Nat) :=
  ((List.range (baseCount y)).filter (retained e y)).map fun a => (e,y,a)
def finalAt (e : Nat) := (List.range 651).flatMap (atY e)
def placements := indices.flatMap finalAt

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem rootCert : changesOK := by decide +kernel
end Schur.Join.Contact
