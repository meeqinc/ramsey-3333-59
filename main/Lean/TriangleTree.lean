import Std

/-!
A kernel checker for a three-colour triangle search on fifteen indices.
A bit of s records a known edge. Both directions are inserted. The
untrusted data only supplies a choice of edges and some forced steps.
There is no test of an external solver's return code.
-/
namespace Schur.TriangleTree
abbrev Graph := Nat → Nat → Nat

structure Valid (C : Graph) : Prop where
  symm : ∀ a b, a < 15 → b < 15 → C a b = C b a
  col : ∀ a b, a < 15 → b < 15 → a ≠ b → C a b < 3
  tri : ∀ a b d, a < 15 → b < 15 → d < 15 → a ≠ b → a ≠ d → b ≠ d →
    C a b = C a d → C a b = C b d → False

def pos (x c : Nat) := 48*x+16*c
def put (s a b c : Nat) : Nat :=
  s ||| 2^(pos a c + b) ||| 2^(pos b c + a)

def hit (s a b c : Nat) : Bool :=
  (((s >>> pos a c) &&& (s >>> pos b c)) &&& 32767) != 0

def Known (C : Graph) (s : Nat) : Prop :=
  ∀ a b c, a < 15 → b < 15 → c < 3 → s.testBit (pos a c + b) → a ≠ b ∧ C a b = c

theorem empty (C : Graph) : Known C 0 := by
  intro a b c _ _ _ e
  simp at e

variable {C : Graph} {s a b c : Nat}

theorem Known.more (h : Known C s) (v : Valid C) (ha : a < 15) (hb : b < 15)
    (neq : a ≠ b) (col : C a b = c) : Known C (put s a b c) := by
  have hc : c < 3 := col ▸ v.col a b ha hb neq
  intro x y k hx hy hk hp
  simp only [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hp
  rcases hp with (hp|hp)|hp
  · exact h x y k hx hy hk hp
  · unfold pos at hp
    have : x = a := by omega
    have : y = b := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨neq,col⟩
  · unfold pos at hp
    have : x = b := by omega
    have : y = a := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨Ne.symm neq,(v.symm b a hb ha).trans col⟩

theorem Known.free (h : Known C s) (v : Valid C) (ha : a < 15) (hb : b < 15)
    (neq : a ≠ b) (col : C a b = c) : hit s a b c = false := by
  have hc : c < 3 := col ▸ v.col a b ha hb neq
  suffices (((s >>> pos a c) &&& (s >>> pos b c)) &&& 32767) = 0 by simp [hit,this]
  apply Classical.byContradiction
  intro bad
  obtain ⟨d,hd⟩ := Nat.exists_testBit_of_ne_zero bad
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hd
  have dh : d < 15 := by
    apply Classical.byContradiction
    intro t
    have w : (32767 : Nat) < 2^d := Nat.lt_of_lt_of_le (by decide : 32767 < 2^15)
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow w).symm.trans hd.2)
  obtain ⟨ad,e⟩ := h a d c ha dh hc hd.1.1
  obtain ⟨bd,f⟩ := h b d c hb dh hc hd.1.2
  exact v.tri a b d ha hb dh neq ad bd (col.trans e.symm) (col.trans f.symm)

def ok (x y : Nat) : Bool := x < y && y < 15

def force (s a b k : Nat) : Bool :=
  (k == 0 || hit s a b 0) && (k == 1 || hit s a b 1) && (k == 2 || hit s a b 2)

theorem Known.forced (h : Known C s) (v : Valid C) (ab : ok a b)
    (e : force s a b c) : Known C (put s a b c) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ab
  have ha := Nat.lt_trans ab.1 ab.2
  have ne := Nat.ne_of_lt ab.1
  have lim := v.col a b ha ab.2 ne
  have k := h.free v ha ab.2 ne rfl
  apply h.more v ha ab.2 ne
  rcases (by omega : C a b = 0 ∨ C a b = 1 ∨ C a b = 2) with eq|eq|eq <;>
    rw [eq] at k ⊢ <;> simp [force,k] at e <;> simp_all

/-- For n forced edges, each ten-bit word contains the pair and the colour.
The last eight bits specify the next split. -/
def follow (done : Nat → Nat → Nat → Bool) (s w : Nat) : Nat → Bool
  | 0 => ok (w / 16) (w % 16) && done s (w / 16) (w % 16)
  | n+1 =>
    let i := w / 16 % 16
    let j := w % 16
    let k := w / 256 % 4
    ok i j && force s i j k && follow done (put s i j k) (w / 1024) n

theorem follow_sound {f : Nat → Nat → Nat → Bool} (v : Valid C)
    (finish : ∀ s a b, Known C s → ok a b → f s a b → False)
    (w n : Nat) (h : Known C s) (e : follow f s w n) : False := by
  induction n generalizing s w with
  | zero =>
    simp only [follow,Bool.and_eq_true] at e
    exact finish s _ _ h e.1 e.2
  | succ n ih =>
    simp only [follow,Bool.and_eq_true] at e
    exact ih _ (h.forced v e.1.1 e.1.2) e.2

inductive Tree
  | d
  | b (w : Nat) (x y z : Tree)
open Tree

def check : Tree → Nat → Bool
  | d, _ => false
  | Tree.b w x y z, s =>
    follow (fun t i j =>
      (hit t i j 0 || check x (put t i j 0)) &&
      (hit t i j 1 || check y (put t i j 1)) &&
      (hit t i j 2 || check z (put t i j 2))) s (w / 128) (w % 128)

theorem check_sound (v : Valid C) (p : Tree) (h : Known C s) (e : check p s) : False := by
  induction p generalizing s with
  | d => simp [check] at e
  | b w x y z ix iy iz =>
    simp only [check] at e
    refine follow_sound v ?_ _ _ h e
    intro t i j u ij e'
    simp only [ok,decide_eq_true_eq,Bool.and_eq_true] at ij e'
    have hi := Nat.lt_trans ij.1 ij.2
    have ne := Nat.ne_of_lt ij.1
    have lim := v.col i j hi ij.2 ne
    rcases (by omega : C i j = 0 ∨ C i j = 1 ∨ C i j = 2) with eq|eq|eq
    · exact ix (u.more v hi ij.2 ne eq) (by simpa [u.free v hi ij.2 ne eq] using e'.1.1)
    · exact iy (u.more v hi ij.2 ne eq) (by simpa [u.free v hi ij.2 ne eq] using e'.1.2)
    · exact iz (u.more v hi ij.2 ne eq) (by simpa [u.free v hi ij.2 ne eq] using e'.2)

end Schur.TriangleTree

namespace Schur.TriangleTree

def stars (t : List Nat) (s : Nat) (x : Nat) : Nat :=
  match t with
  | [] => s
  | u :: t => stars t (put (put s 0 x (u / 3)) 1 x (u % 3)) (x+1)

def start (t : List Nat) : Nat := stars t (put 0 0 1 0) 2

def Absent (t : List Nat) : Prop := ∀ C : Graph, Valid C → Known C (start t) → False

theorem checked (t : List Nat) (p : Tree) (ok : check p (start t)) : Absent t :=
  fun _ v h => check_sound v p h ok

end Schur.TriangleTree
