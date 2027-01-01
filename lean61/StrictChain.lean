import StrictMarks

/-! Positive references in their observed order, as clauses rather than
original identifiers. An opposite pair is allowed in the line being
added, but is unusable as a reference. -/
namespace Schur.Live.Strict

def Taut (q : Row) := ∃ l∈q, flip l∈q
def Sane (D : Bad) := ∀ l, D l → ¬ D (flip l)
def Fresh (D : Bad) (l : Nat) := ¬D l ∧ ¬D (flip l)

inductive Chain (L : Nat) (P : Family) : Bad → Prop where
  | clash {D : Bad} (q : Row) (present : P q) (live : q.isEmpty=false)
      (all : ∀ x∈q, D x) : Chain L P D
  | unit {D : Bad} (s r : List Nat) (l : Nat) (present : P (s++l::r).toArray)
      (left : ∀ x∈s, D x) (openLit : Fresh D l) (right : ∀ x∈r, D x)
      (small : flip l<L) (next : Chain L P (plus D (flip l))) : Chain L P D

def Supports (b : Store) (P : Family) :=
  ∀ q, P q → ¬Taut q → q∈b

variable {L e l i : Nat} {a : Marks} {D : Bad} {q : Row} {s r : List Nat}
  {b : Store} {P : Family}

theorem flip_twice (x : Nat) : flip (flip x) = x := by
  unfold flip
  split <;> split <;> omega

theorem flip_ne (x : Nat) : x ≠ flip x := by
  unfold flip;split <;> omega

theorem saneAdd (h : Sane D) (k : ¬D (flip i)) : Sane (plus D i) := by
  intro x h1 h2
  rcases h1 with rfl|u
  · exact h2.elim (Ne.symm (flip_ne x)) k
  rcases h2 with rfl|v
  · rw [flip_twice] at k
    contradiction
  exact h x u v

theorem noPair (h : Sane D) (m : ∀ x∈q, D x) : ¬Taut q := by
  rintro ⟨x,hx,hy⟩
  exact h x (m x hx) (m _ hy)

theorem oneOpen (h : Sane D) (f : Fresh D l)
    (m : ∀ x∈s, D x) (n : ∀ x∈r, D x) : ¬Taut (s++l::r).toArray := by
  apply noPair (saneAdd h f.2)
  intro x hx
  rw [List.mem_toArray,List.mem_append,List.mem_cons] at hx
  exact hx.elim (fun v => .inr (m _ v)) (fun v => v.imp_right (n x))

theorem indexed (h : Chain L P D) (p : Supports b P) (sane : Sane D)
    (m : Tracks L b.size a D) :
    ∃ H : List Nat, ∃ a', H.foldl (hint b b.size) (.more a) = .done a' ∧
      a'.size=L ∧ Clean b.size a' := by
  induction h generalizing a with
  | clash q present live all =>
    obtain ⟨i,hi⟩ := Array.mem_iff_getElem?.mp (p q present (noPair sane all))
    refine ⟨[i],a,?_,m.length,m.clean⟩
    simpa [hint,hi] using conflict m all live
  | unit s r l present left fresh right small _ ih =>
    have k : Sane (plus _ (flip l)) := saneAdd sane (by rw [flip_twice];exact fresh.1)
    obtain ⟨i,hi⟩ := Array.mem_iff_getElem?.mp
      (p _ present (oneOpen sane fresh left right))
    obtain ⟨ls,a',w,y,z⟩ := ih k (m.new small)
    refine ⟨i::ls,a',?_,y,z⟩
    simp only [List.foldl_cons,hint,hi,Option.getD_some,propagate m left fresh.1 right]
    exact w

theorem replayable (h : Chain L P (initialBad q)) (p : Supports b P) (ok : ¬Taut q)
    (range : ∀ i∈q, i<L) (age : Old b.size a) (size : a.size=L) :
    ∃ ids a', replay b a q ids = .done a' ∧ a'.size=L ∧ Clean b.size a' := by
  have safe : Sane (initialBad q) := fun i r t => ok ⟨i,r,t⟩
  obtain ⟨H,a',k,v,m⟩ := indexed h p safe (beginLine age size range)
  refine ⟨H.toArray,a',?_,v,m⟩
  rw [replay,← Array.foldl_toList]
  exact k

end Schur.Live.Strict
