import StrictProof

/-! One cell per variable as used in the simultaneous checker. The cell
stores the signed literal made false, with its variable number attached.
Opposite signs occupy the same cell. -/
namespace Schur.Live.Strict
abbrev Cells := Nat → Option Nat
def slot (l : Nat) := l/2
def emptyCells : Cells := fun _ => none
def write (s : Cells) (l i : Nat) := if i=slot l then some l else s i
def free (s : Cells) (l : Nat) := (s (slot l)).isNone
def marked (s : Cells) (l : Nat) := s (slot l)=some l
def consistent (s : Cells) := ∀ i x, s i = some x → slot x = i

variable {s : Cells} {l x : Nat} {q : Row} {A B : List Nat}

theorem sameSlot (l : Nat) : slot (flip l) = slot l := by
  unfold slot flip; split <;> omega

theorem otherSide (k : slot x=slot l) (d : x≠l) : x=flip l := by
  unfold slot at k; unfold flip; split <;> omega

theorem nextState (s : Cells) (l : Nat) (h : consistent s) :
    consistent (write s l) := by
  intro i x e
  unfold write at e
  split at e
  · simp at e; subst x;symm;assumption
  exact h _ _ e

theorem vacancy (f : free s l=true) : Fresh (marked s) l := by
  have m : s (slot l)=none := Option.isNone_iff_eq_none.mp f
  simp [Fresh,marked,sameSlot,m]

theorem writeMark (h : ¬ marked s (flip l)) :
    marked (write s l) = plus (marked s) l := by
  funext x
  apply propext
  by_cases e : x=l
  · simp [plus,marked,write,e]
  have n : slot x=slot l → ¬marked s x := by
    intro t
    rw [otherSide t e]
    exact h
  by_cases k : slot x=slot l
  · have q := n k
    simp only [plus,e,false_or,q]
    simp [marked,write,k,Ne.symm e]
  simp [plus,marked,write,k,e]

def seed : List Nat → Cells → Option Cells
  | [], s => some s
  | l::ls, s =>
    if s (slot l) == some (flip l) then none else seed ls (write s l)

theorem seeded (s : Cells) (h : consistent s) (A : List Nat) :
    match seed A s with
    | none => ∃ l∈A, marked s (flip l) ∨ flip l ∈ A
    | some t => consistent t ∧ ∀ l, marked t l ↔ l∈A ∨ marked s l := by
  induction A generalizing s with
  | nil => simp [seed,h]
  | cons x A ih =>
    rw [seed]
    by_cases e : (s (slot x) == some (flip x)) = true
    · rw [ite_eq_left e]
      exact ⟨x,List.mem_cons_self,.inl (by
        rw [marked,sameSlot];exact beq_iff_eq.mp e)⟩
    · rw [ite_eq_right e]
      have ne : ¬marked s (flip x) := by
        rw [marked,sameSlot];exact mt beq_iff_eq.mpr e
      have w := ih (write s x) (nextState s x h)
      rw [writeMark ne] at w
      cases eq : seed A (write s x) with
      | none =>
        rw [eq] at w
        obtain ⟨l,k,r⟩ := w
        refine ⟨l,List.mem_cons_of_mem _ k,?_⟩
        rcases r with (u|u)|u
        · exact .inr (List.mem_cons.mpr (.inl u))
        · exact .inl u
        exact .inr (List.mem_cons_of_mem _ u)
      | some t =>
        rw [eq] at w
        obtain ⟨p,r⟩ := w
        exact ⟨p,by intro l;simp only [r,List.mem_cons,plus];grind⟩

theorem line (q : Row) :
    match seed q.toList emptyCells with
    | none => Taut q
    | some s => consistent s ∧ marked s=initialBad q := by
  have m := seeded emptyCells (by simp [consistent,emptyCells]) q.toList
  cases e : seed q.toList emptyCells with
  | none =>
    rw [e] at m
    simpa [Taut,marked,emptyCells] using m
  | some s =>
    rw [e] at m
    obtain ⟨h,p⟩ := m
    exact ⟨h,by funext l;apply propext;simpa [initialBad,marked,emptyCells] using p l⟩

end Schur.Live.Strict
