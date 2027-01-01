import Std

/-! A positive-hint reverse unit propagation checker. Literals are stored
as the unsigned binary LRAT numbers, 2*(v+1) plus a negation bit. A mark
records a falsified literal. The epoch is increased on every addition,
so clearing the array or retaining an undo list is unnecessary. -/
namespace Schur.Live
abbrev Row := Array Nat
abbrev Marks := Array Nat
abbrev Model := Nat → Bool

def TrueLit (f : Model) (l : Nat) : Prop :=
  f (l/2-1) = decide (l%2 = 0)

def Holds (f : Model) (c : Row) : Prop :=
  ∃ l ∈ c, TrueLit f l

@[inline] def flip (l : Nat) := if l%2 = 0 then l+1 else l-1

variable {f : Model} {a : Marks} {e l x u : Nat} {h : Prop} {c : Row}

theorem opposite (t : TrueLit f l) : ¬TrueLit f (flip l) := by
  intro v
  have d : flip l / 2 = l/2 := by unfold flip; split <;> omega
  unfold TrueLit at t v
  rw [d,t] at v
  have eq : l%2=0 ↔ flip l%2=0 := by simpa using v
  unfold flip at eq
  split at eq <;> omega

@[inline] def stamp (a : Marks) (l : Nat) := a[l]?.getD 0
@[inline] def mark (e : Nat) (a : Marks) (l : Nat) := a.setIfInBounds l e

def Old (e : Nat) (a : Marks) := ∀ l, stamp a l < e
def Clean (e : Nat) (a : Marks) := ∀ l, stamp a l ≤ e
structure Safe (e : Nat) (a : Marks) (h : Prop) (f : Model) : Prop where
  bound : Clean e a
  sound : h → ∀ l, stamp a l = e → ¬ TrueLit f l

theorem Old.fresh (p : Old e a) : Safe e a h f :=
  ⟨fun l => Nat.le_of_lt (p l),fun _ l eq => False.elim ((Nat.ne_of_lt (p l)) eq)⟩

theorem Safe.put (p : Safe e a h f) (bad : h → ¬TrueLit f x) : Safe e (mark e a x) h f := by
  by_cases hx : x < a.size
  · have eq (j) : stamp (mark e a x) j = if x=j then e else stamp a j := by
      simp [mark,stamp,Array.getElem?_setIfInBounds,hx]; split <;> rfl
    constructor
    · intro j
      rw [eq]; split
      · exact Nat.le_refl e
      exact p.bound j
    · intro t j v
      rw [eq] at v
      split at v
      · subst j
        exact bad t
      exact p.sound t j v
  simpa [mark, Array.setIfInBounds, hx] using p

def deny (e : Nat) (a : Marks) (c : Row) : Marks := c.foldl (mark e) a

theorem denied (p : Old e a) : Safe e (deny e a c) (¬Holds f c) f := by
  apply Array.foldl_induction (as:=c) (fun _ b => Safe e b (¬Holds f c) f) p.fresh
  intro i b r
  exact r.put (fun no yes => no ⟨_,Array.getElem_mem i.isLt,yes⟩)

/-- Zero means that all examined literals are marked. One means that
two or more are unmarked. A unique candidate l is stored as l+2. -/
@[inline] def visit (e : Nat) (a : Marks) (u l : Nat) : Nat :=
  if stamp a l == e then u else if u == 0 then l+2 else 1

@[inline] def scan (e : Nat) (a : Marks) (c : Row) :=
  c.foldl (visit e a) 0

private theorem keep {xs : List Nat} (p : u=l+2 ∨ u=1) :
    xs.foldl (visit e a) u = l+2 ∨ xs.foldl (visit e a) u = 1 := by
  induction xs generalizing u with
  | nil => exact p
  | cons x xs ih =>
    apply ih
    unfold visit
    split
    · exact p
    split
    · rename_i t
      have := beq_iff_eq.mp t
      omega
    exact .inr rfl

theorem scan_lit (p : Safe e a h f) (t : h) (m : l ∈ c) (v : TrueLit f l) :
    scan e a c = l+2 ∨ scan e a c = 1 := by
  have lm : l ∈ c.toList := by simpa using m
  obtain ⟨ys,zs,q⟩ := List.mem_iff_append.mp lm
  have diff := fun eq => p.sound t l eq v
  unfold scan
  rw [← Array.foldl_toList,q,List.foldl_append,List.foldl_cons]
  apply keep
  simp only [visit,beq_iff_eq]
  split
  · contradiction
  split
  · exact .inl rfl
  exact .inr rfl

end Schur.Live
