import Std

/-! A compact resolution proof. A clause is a natural number whose bits
at 2*i and 2*i+1 mean the positive and negative literals for i. No check
that the two parents actually mention the pivot is needed. Flipping an
absent bit only adds a literal, and so amounts to weakening. -/
namespace Schur.BitProof

def pos (i : Nat) : Nat := 2^(2*i)
def neg (i : Nat) : Nat := 2^(2*i+1)
def any : Nat := 3
def Holds (v : Nat → Prop) (c : Nat) : Prop :=
  ∃ i, (c.testBit (2*i) = true ∧ v i) ∨ (c.testBit (2*i+1) = true ∧ ¬v i)

variable {v : Nat → Prop} {a b i : Nat}

theorem yes (p : v i) : Holds v (pos i) :=
  ⟨i,.inl ⟨by simp [pos],p⟩⟩
theorem no (p : ¬v i) : Holds v (neg i) :=
  ⟨i,.inr ⟨by simp [neg],p⟩⟩
theorem always (v : Nat → Prop) : Holds v any := by
  by_cases h : v 0
  · exact ⟨0,.inl ⟨by decide,h⟩⟩
  · exact ⟨0,.inr ⟨by decide,h⟩⟩
theorem impossible (h : Holds v 0) : False := by
  obtain ⟨i,h⟩ := h
  simp at h
theorem left (h : Holds v a) (b : Nat) : Holds v (a ||| b) := by
  obtain ⟨i,h⟩ := h
  rcases h with ⟨r,p⟩|⟨r,p⟩
  · exact ⟨i,.inl ⟨by simp [Nat.testBit_or,r],p⟩⟩
  exact ⟨i,.inr ⟨by simp [Nat.testBit_or,r],p⟩⟩
theorem right (a : Nat) (h : Holds v b) : Holds v (a ||| b) :=
  Nat.or_comm _ _ ▸ left h a

def merge (a b i : Nat) : Nat := (a ^^^ pos i) ||| (b ^^^ neg i)

theorem resolve (ha : Holds v a) (hb : Holds v b) (i : Nat) : Holds v (merge a b i) := by
  unfold merge
  by_cases p : v i
  · apply right
    obtain ⟨j,h⟩ := hb
    rcases h with ⟨r,q⟩|⟨r,q⟩
    · exact ⟨j,.inl ⟨by simp [neg,Nat.testBit_xor,r,
        show 2*i+1 ≠ 2*j by omega],q⟩⟩
    have ne : i ≠ j := fun h => q (h ▸ p)
    exact ⟨j,.inr ⟨by simp [neg,Nat.testBit_xor,r,
      show 2*i ≠ 2*j by omega],q⟩⟩
  apply left
  obtain ⟨j,h⟩ := ha
  rcases h with ⟨r,q⟩|⟨r,q⟩
  · have ne : i ≠ j := fun h => p (h.symm ▸ q)
    exact ⟨j,.inl ⟨by simp [pos,Nat.testBit_xor,r,
      show 2*i ≠ 2*j by omega],q⟩⟩
  exact ⟨j,.inr ⟨by simp [pos,Nat.testBit_xor,r,
    show 2*i ≠ 2*j+1 by omega],q⟩⟩

structure Proof (f : Nat → Nat) where
  val : Nat
  valid : ∀ v : Nat → Prop, (∀ i, Holds v (f i)) → Holds v val

def start (f : Nat → Nat) (i : Nat) : Proof f :=
  ⟨f i,fun _ h => h i⟩

def step (f : Nat → Nat) (p q : Proof f) (i : Nat) : Proof f :=
  ⟨merge p.val q.val i,fun v h => resolve (p.valid v h) (q.valid v h) i⟩

theorem unsat {f : Nat → Nat} (p : Proof f) (e : p.val = 0) :
    ¬ ∃ v, ∀ i, Holds v (f i) := by
  rintro ⟨v,h⟩
  exact impossible (e ▸ p.valid v h)

end Schur.BitProof
