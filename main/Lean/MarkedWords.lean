import MarkedPool

/-! Two types of receiving chart of order 16. The three-colour tables
are not required to have a prescribed automorphism group. -/
namespace Schur.Join.Marked.Full
open Sixteen Walk

def each (k : Nat → List (List Nat)) : List (List Nat) :=
  (List.range 16).flatMap k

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
    (h : a < 16) (e : l ∈ k a) : l ∈ each k :=
  List.mem_flatMap.mpr ⟨a,List.mem_range.mpr h,e⟩

variable {a b c d e t : Nat}
theorem pathStart (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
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

theorem four (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16)
    (ok : word4 t 0 a b c d) : [a,b,c,d] ∈ walks t 4 :=
  pathStart ha hb hc hd ok (by simp [grow])

theorem five (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) (he : e < 16)
    (ok : word5 t 0 a b c d e) : [a,b,c,d,e] ∈ walks t 5 := by
  have p := Bool.and_eq_true_iff.mp ok
  apply pathStart ha hb hc hd p.1
  simp only [grow,show (5:Nat) ≠ 4 by decide,ite_false]
  apply inside he
  simp [p.2]

def width (t n : Nat) := if t=U then 1 else if n=4 then 6 else 5
def stem (t n a : Nat) := (List.range n).map (slot (words16 t n >>> (20*a)))
def action (t i : Nat) := slot (ordinary16 t >>> (64*i))
def matchWord (t n s : Nat) (w : List Nat) : Bool :=
  let a := (s >>> 8) % 16
  let i := s % 256
  a < width t n && i < (if t=U then 160 else 32) && (stem t n a).map (action t i) == w

def checkSequence (t n : Nat) : Nat → List (List Nat) → Bool
  | _, [] => true
  | s, w::ws => matchWord t n s w && checkSequence t n (s >>> 12) ws

def accepted (t n : Nat) := checkSequence t n (moves16 t n) (walks t n)

set_option maxHeartbeats 12000000
set_option maxRecDepth 15000

theorem accepts {n : Nat} (h : t=U ∨ t=T) (l : n=4 ∨ n=5) : accepted t n := by
  rcases h with rfl|rfl <;> rcases l with rfl|rfl <;> decide +kernel

theorem assigned {n s : Nat} {W : List Nat} {M : List (List Nat)}
    (h : checkSequence t n s M) (w : W ∈ M) :
    ∃ a i, a < width t n ∧ i < (if t=U then 160 else 32) ∧ (stem t n a).map (action t i) = W := by
  induction M generalizing s with
  | nil => contradiction
  | cons v vs ih =>
    simp only [checkSequence,matchWord,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases List.mem_cons.mp w with e|y
    · exact ⟨_,_,h.1.1.1,h.1.1.2,h.1.2.trans e.symm⟩
    exact ih h.2 y

theorem accept {W : List Nat} (h : shape t 0 W) (small : ∀ a ∈ W, a < 16) :
    W ∈ walks t W.length := by
  match W with
  | [a,b,c,d] =>
    exact four (small a (by simp)) (small b (by simp)) (small c (by simp)) (small d (by simp)) h
  | [a,b,c,d,e] =>
    exact five (small a (by simp)) (small b (by simp)) (small c (by simp)) (small d (by simp))
      (small e (by simp)) h
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_::_ => contradiction
end Schur.Join.Marked.Full
