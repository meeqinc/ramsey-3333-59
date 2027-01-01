import Clebsch

/-! Kernel-checked splitting on the 80 pairs outside a specified first
colour. At surviving leaves we check the proposed change of labels
on all distinct ordered pairs and keep the root fixed. -/
namespace Schur.Sixteen
open Clebsch

-- Two bits per entry, row major, least significant entry first.
def U : Nat := 0xc525884a3156212a4c5894a25322528614c96a129638206558ae0419624b89058942e64125a0b19184864da4128197684a1069d828641a74a119069caa955003
def T : Nat := 0xc519884a3156212a4c6494a253225a0614c962925a38241994ae0065624b81858942e64125a0b91186106da412819768488649d828581a74a125069caa955003
def paint (t a b : Nat) : Nat := (t >>> (32*a+2*b)) % 4
def slot (p a : Nat) : Nat := (p >>> (4*a)) % 16
theorem slot_lt (p a : Nat) : slot p a < 16 := Nat.mod_lt _ (by decide)

def Fits (C : Edges) : Prop :=
  ∃ t p, (t=U ∨ t=T) ∧ slot p 0 = 0 ∧
    ∀ a b, a < 16 → b < 16 → a ≠ b →
      slot p a ≠ slot p b ∧ C (slot p a) (slot p b) = paint t a b

def pos (a c : Nat) := 48*a + 16*c
def put (s a b c : Nat) := s ||| 2^(pos a c + b) ||| 2^(pos b c + a)
def hit (s a b c : Nat) := (((s >>> pos a c) &&& (s >>> pos b c)) &&& 65535) != 0
def Known (C : Edges) (s : Nat) : Prop := ∀ a b c, a < 16 → b < 16 → c < 3 →
  s.testBit (pos a c + b) → a ≠ b ∧ C a b = c
def testPair (s p t a b : Nat) : Bool :=
  let x := slot p a
  let y := slot p b
  let c := paint t a b
  x != y && (if c = 0 then !free x y else c < 3 && s.testBit (pos x c + y))

def leaf (s p t : Nat) : Bool :=
  slot p 0 == 0 && decide (∀ a b : Fin 16, a ≠ b → testPair s p t a.val b.val = true)
def ok (a b : Nat) : Bool := a < b && b < 16 && free a b

variable {C : Edges} {s a b c : Nat}
theorem empty (C : Edges) : Known C 0 := by
  intro _ _ _ _ _ _ e
  simp at e

theorem Known.toFits (h : Known C s) (v : Ordered C) {p t : Nat}
    (typ : t=U ∨ t=T) (e : leaf s p t) : Fits C := by
  simp only [leaf,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  refine ⟨t,p,typ,e.1,?_⟩
  intro x y hx hy ne
  have r := e.2 ⟨x,hx⟩ ⟨y,hy⟩ (fun h => ne (congrArg Fin.val h))
  change testPair s p t x y at r
  simp only [testPair,Bool.and_eq_true,bne_iff_ne] at r
  refine ⟨r.1,?_⟩
  by_cases q : paint t x y = 0
  · rw [q]
    apply Classical.byContradiction
    intro bad
    have a := (v.first _ _ (slot_lt _ _) (slot_lt _ _) r.1).mp bad
    simp [q,a] at r
  have u := r.2
  simp only [q,ite_false,decide_eq_true_eq,Bool.and_eq_true] at u
  exact (h _ _ _ (slot_lt _ _) (slot_lt _ _) u.1 u.2).2

theorem Ordered.two (v : Ordered C) (q : ok a b) : C a b = 1 ∨ C a b = 2 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at q
  have u := Nat.lt_trans q.1.1 q.1.2
  have ne := Nat.ne_of_lt q.1.1
  have h := (v.first a b u q.1.2 ne).mpr q.2
  have w := v.good.uses a (List.mem_range.mpr u) b (List.mem_range.mpr q.1.2) ne
  simp at w
  omega

theorem Known.more (h : Known C s) (v : Ordered C) (q : ok a b) (e : C a b = c) :
    Known C (put s a b c) := by
  have t := Ordered.two v q
  have hc : c < 3 := by omega
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨ab,hb⟩,_⟩ := q
  have ha := Nat.lt_trans ab hb
  intro x y k hx hy hk hp
  simp only [put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hp
  rcases hp with (hp|hp)|hp
  · exact h x y k hx hy hk hp
  · unfold pos at hp
    have : x = a := by omega
    have : y = b := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨Nat.ne_of_lt ab,e⟩
  · unfold pos at hp
    have : x = b := by omega
    have : y = a := by omega
    have : k = c := by omega
    subst x y k
    exact ⟨Nat.ne_of_gt ab,(v.good.symm b (List.mem_range.mpr hb) a (List.mem_range.mpr ha)).trans e⟩

theorem Known.unblocked (h : Known C s) (v : Ordered C) (q : ok a b)
    (e : C a b = c) : hit s a b c = false := by
  have t := Ordered.two v q
  have hc : c < 3 := by omega
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨ab,hb⟩,_⟩ := q
  have ha := Nat.lt_trans ab hb
  suffices (((s >>> pos a c) &&& (s >>> pos b c)) &&& 65535) = 0 by simp [hit,this]
  apply Classical.byContradiction
  intro bad
  obtain ⟨d,hd⟩ := Nat.exists_testBit_of_ne_zero bad
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at hd
  have u : d < 16 := by
    apply Classical.byContradiction
    intro t
    have w : (65535 : Nat) < 2^d := Nat.lt_of_lt_of_le (by decide : 65535 < 2^16)
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow w).symm.trans hd.2)
  obtain ⟨ad,x⟩ := h a d c ha u hc hd.1.1
  obtain ⟨bd,y⟩ := h b d c hb u hc hd.1.2
  exact v.good.triangle a (List.mem_range.mpr ha) b (List.mem_range.mpr hb) d (List.mem_range.mpr u)
    (Nat.ne_of_lt ab) ad bd (e.trans x.symm) (y.trans e.symm)
end Schur.Sixteen

namespace Schur.Sixteen
open Clebsch
variable {C : Edges} {s a b : Nat}

/-- A run of forced changes followed either by a split or a proposed
permutation. Each forced change takes nine bits, including its colour. -/
def follow (done : Nat → Nat → Bool) (s w : Nat) : Nat → Bool
  | 0 => done s w
  | n+1 =>
    let a := w / 16 % 16
    let b := w % 16
    ok a b && (if w / 256 % 2 = 0
      then hit s a b 2 && follow done (put s a b 1) (w / 512) n
      else hit s a b 1 && follow done (put s a b 2) (w / 512) n)

theorem follow_sound {f : Nat → Nat → Bool} (v : Ordered C)
    (finish : ∀ t u, Known C t → f t u → Fits C)
    (w n : Nat) (h : Known C s) (e : follow f s w n) : Fits C := by
  induction n generalizing s w with
  | zero => exact finish _ _ h e
  | succ n ih =>
    simp only [follow,Bool.and_eq_true] at e
    obtain ⟨q,z⟩ := e
    split at z
    · have z' := Bool.and_eq_true_iff.mp z
      have one := (Ordered.two v q).resolve_right
        (fun d => Bool.false_ne_true ((h.unblocked v q d).symm.trans z'.1))
      exact ih _ (h.more v q one) z'.2
    have z' := Bool.and_eq_true_iff.mp z
    have two := (Ordered.two v q).resolve_left
      (fun d => Bool.false_ne_true ((h.unblocked v q d).symm.trans z'.1))
    exact ih _ (h.more v q two) z'.2

inductive Tree
 | stop
 | fork (w : Nat) (l r : Tree)
 | found (w : Nat) (which : Bool)

open Tree
def check : Tree → Nat → Bool
  | stop,_ => false
  | found w t,s => follow (fun z p => leaf z p (if t then T else U)) s (w/128) (w%128)
  | fork w l r,s =>
    follow (fun z a =>
      let x := a / 16
      let y := a % 16
      ok x y && (hit z x y 1 || check l (put z x y 1)) &&
        (hit z x y 2 || check r (put z x y 2))) s (w/128) (w%128)

theorem sound (v : Ordered C) (t : Tree) (h : Known C s) (e : check t s) : Fits C := by
  induction t generalizing s with
  | stop => simp [check] at e
  | found w t =>
    simp only [check] at e
    refine follow_sound v ?_ _ _ h e
    intro z p k l
    exact k.toFits v (by cases t <;> simp) l
  | fork w l r il ir =>
    simp only [check] at e
    refine follow_sound v ?_ _ _ h e
    intro z a k test
    simp only [Bool.and_eq_true] at test
    obtain ⟨⟨q,m⟩,n⟩ := test
    rcases Ordered.two v q with one|two
    · exact il (k.more v q one) (by simpa [k.unblocked v q one] using m)
    exact ir (k.more v q two) (by simpa [k.unblocked v q two] using n)

end Schur.Sixteen
