import StrictSlots

/-! Functional reading of references using one cell per variable.
The one exceptional entry in a forcing row must refer to a free cell.
A repeated free literal occupies two positions and is rejected. -/
namespace Schur.Live.Strict
abbrev Data := Nat → Row
def contents (b : Data) : Family := fun q => q.isEmpty=false ∧ ∃ i, b i=q

def pending (s : Cells) (A : List Nat) :=
  A.filter fun x => s (slot x) != some x

def read (L : Nat) (b : Data) (s : Cells) : List Nat → Bool
  | [] => false
  | i::R =>
    let q := b i
    if q.isEmpty then false else
    match pending s q.toList with
    | [] => R.isEmpty
    | [l] => free s l && decide (flip l < L) && read L b (write s (flip l)) R
    | _ => false

variable {s : Cells} {l i L : Nat} {A R : List Nat} {b : Data} {q : Row}

theorem finished (d : pending s A = []) : ∀ x∈A, marked s x := by
  intro x hx
  have n : x ∉ pending s A := by simp [d]
  simp [pending,hx] at n
  exact n

theorem single (d : pending s A=[l]) :
    ∃ p r, A=p++l::r ∧ (∀ x∈p, marked s x) ∧ ∀ x∈r, marked s x := by
  induction A with
  | nil => simp [pending] at d
  | cons x A ih =>
    by_cases e : marked s x
    · have k : pending s A=[l] := by simpa [pending,show s (slot x) = some x from e] using d
      obtain ⟨p,r,h,v,w⟩ := ih k
      refine ⟨x::p,r,by simp [h],?_,w⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact e
      exact v i m
    have k : x=l ∧ pending s A = [] := by simpa [pending,show s (slot x) ≠ some x from e] using d
    exact ⟨[],A,by simp [k.1],by simp,finished k.2⟩

theorem chain (v : read L b s R = true) : Chain L (contents b) (marked s) := by
  induction R generalizing s with
  | nil => contradiction
  | cons i R ih =>
    by_cases e : (b i).isEmpty = true
    · simp [read,e] at v
    have live := Bool.eq_false_iff.mpr e
    simp only [read,live,Bool.false_eq_true,ite_false] at v
    cases k : pending s (b i).toList with
    | nil =>
      exact .clash (b i) ⟨live,i,rfl⟩ live (by simpa using finished k)
    | cons x T =>
      cases T with
      | cons y Y => simp [k] at v
      | nil =>
        simp only [k,Bool.and_eq_true,decide_eq_true_eq] at v
        obtain ⟨⟨f,m⟩,rest⟩ := v
        obtain ⟨p,r,z,u,y⟩ := single k
        have q : b i=(p++x::r).toArray := by rw [← z]
        have h := ih rest
        have j := vacancy f
        rw [writeMark (by rw [flip_twice];exact j.1)] at h
        exact .unit p r x ⟨by rw [← q];exact live,i,q⟩ u j y m h

def addition (L : Nat) (b : Data) (q ids : Row) :=
  (q.all fun i => i<L) && match seed q.toList emptyCells with
  | none => ids.isEmpty
  | some s => read L b s ids.toList

theorem checked {ids : Row} (h : addition L b q ids = true) :
    (∀ i∈q, i<L) ∧ (Taut q ∨ Chain L (contents b) (initialBad q)) := by
  obtain ⟨k,v⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun _ p => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp k _ p),?_⟩
  have d := line q
  cases e : seed q.toList emptyCells with
  | none => rw [e] at d;exact .inl d
  | some s =>
    rw [e] at d v
    obtain ⟨_,eq⟩ := d
    rw [← eq]
    exact .inr (chain v)

end Schur.Live.Strict
