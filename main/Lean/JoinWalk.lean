import JoinMinimal

/-! An ordered path on four vertices, or a cycle on five, in one
of the two receiver charts. Here the path edges have colour 0 in the
receiver chart; all its other edges have colour 2. -/
namespace Schur.Join.Walk
open Sixteen

def word4 (t h a b c d : Nat) : Bool :=
  paint t a b == h && paint t a c == 2 && paint t b c == h &&
  paint t a d == 2 && paint t b d == 2 && paint t c d == h

def last (t h a b c d e : Nat) : Bool :=
  paint t a e == h && paint t b e == 2 && paint t c e == 2 && paint t d e == h

def word5 (t h a b c d e : Nat) : Bool :=
  word4 t h a b c d && last t h a b c d e

def each (k : Nat → List (List Nat)) : List (List Nat) :=
  (List.range 15).flatMap k

def grow (t len a b c d : Nat) : List (List Nat) :=
  if len = 4 then [[a,b,c,d]] else
    each fun e => if last t 0 a b c d e then [[a,b,c,d,e]] else []

def walks (t len : Nat) : List (List Nat) :=
  each fun a => each fun b => if paint t a b == 0 then
    each fun c => if paint t a c == 2 && paint t b c == 0 then
      each fun d => if paint t a d == 2 && paint t b d == 2 && paint t c d == 0 then
        grow t len a b c d
      else []
    else []
  else []

theorem inside {a : Nat} {k : Nat → List (List Nat)} {l : List Nat}
    (h : a < 15) (e : l ∈ k a) : l ∈ each k :=
  List.mem_flatMap.mpr ⟨a,List.mem_range.mpr h,e⟩

variable {a b c d e t : Nat}
theorem pathStart (ha : a < 15) (hb : b < 15) (hc : c < 15) (hd : d < 15)
    (ok : word4 t 0 a b c d) {n} {L : List Nat} (h : L ∈ grow t n a b c d) :
    L ∈ walks t n := by
  simp only [word4,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨ab,ac⟩,bc⟩,ad⟩,bd⟩,cd⟩ := ok
  unfold walks
  apply inside ha
  apply inside hb
  simp only [ab,beq_self_eq_true,ite_true]
  apply inside hc
  simp only [ac,bc,beq_self_eq_true,Bool.and_self,ite_true]
  apply inside hd
  simpa only [ad,bd,cd,beq_self_eq_true,Bool.and_self,ite_true] using h

theorem four (ha : a < 15) (hb : b < 15) (hc : c < 15) (hd : d < 15)
    (ok : word4 t 0 a b c d) : [a,b,c,d] ∈ walks t 4 :=
  pathStart ha hb hc hd ok (by simp [grow])

theorem five (ha : a < 15) (hb : b < 15) (hc : c < 15) (hd : d < 15) (he : e < 15)
    (ok : word5 t 0 a b c d e) : [a,b,c,d,e] ∈ walks t 5 := by
  have p := Bool.and_eq_true_iff.mp ok
  apply pathStart ha hb hc hd p.1
  simp only [grow,show (5:Nat) ≠ 4 by decide,ite_false]
  apply inside he
  simp [p.2]

set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

theorem U4 : (walks U 4).length = 120 := by decide +kernel
theorem U5 : (walks U 5).length = 110 := by decide +kernel
theorem T4 : (walks T 4).length = 144 := by decide +kernel
theorem T5 : (walks T 5).length = 110 := by decide +kernel

end Schur.Join.Walk
