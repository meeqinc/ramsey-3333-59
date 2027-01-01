import LiveHint

/-! Each input gets a fresh store. Deletions leave a hole. An addition
names a fresh position and is kept only after reverse unit propagation.
Empty rows already in the store are ignored. -/
namespace Schur.Live

inductive Action where
  | add (id : Nat) (row refs : Row)
  | del (ids : Row)

inductive State where
  | rejected
  | live (b : Store) (a : Marks)
  | proved

def Consistent (f : Model) : State → Prop
  | .rejected => True
  | .live b a => Active b f ∧ Old b.size a
  | .proved => False

@[inline] def removeAt (b : Store) (i : Nat) := b.setIfInBounds i #[]
def discard (b : Store) (ids : Row) := ids.foldl removeAt b
def extend (b : Store) (i : Nat) (c : Row) : Store :=
  if i == b.size then b.push c else (b ++ Array.replicate (i-b.size) #[]).push c

def insert (b : Store) (a : Marks) (i : Nat) (c ids : Row) : State :=
  if i < b.size || i-b.size > 1000000 then .rejected else
  match replay b a c ids with
  | .done next =>
    if c.isEmpty then .proved else .live (extend b i c) next
  | _ => .rejected

def step (s : State) (x : Action) : State :=
  match s with
  | .live b a => match x with
    | .add i c refs => insert b a i c refs
    | .del ids => .live (discard b ids) a
  | _ => s

variable {a : Marks} {b : Store} {f : Model} {i : Nat} {c ids : Row} {s : State}

theorem removed (p : Active b f) : Active (removeAt b i) f := by
  intro q m live
  obtain ⟨j,eq⟩ := Array.mem_iff_getElem?.mp m
  rw [removeAt,Array.getElem?_setIfInBounds] at eq
  split at eq
  · split at eq <;> simp_all
  exact p q (Array.mem_iff_getElem?.mpr ⟨j,eq⟩) live

theorem discarded (p : Active b f) : Active (discard b ids) f ∧ (discard b ids).size=b.size := by
  apply Array.foldl_induction (as:=ids) (f:=removeAt) (init:=b)
    (fun _ d => Active d f ∧ d.size=b.size) ⟨p,rfl⟩
  intro i d h
  exact ⟨removed h.1,by simp [removeAt,h.2]⟩

theorem extended (p : Active b f) (q : Holds f c) :
    Active (extend b i c) f ∧ b.size < (extend b i c).size := by
  unfold extend
  split
  · refine ⟨?_,by simp⟩
    intro v h r
    rcases Array.mem_push.mp h with h|rfl
    · exact p _ h r
    exact q
  refine ⟨?_,by simp⟩
  intro v h r
  rcases Array.mem_push.mp h with h|rfl
  · rcases Array.mem_append.mp h with t|t
    · exact p _ t r
    have e : v = #[] := (Array.mem_replicate.mp t).2
    simp [e] at r
  exact q

theorem inserted (db : Active b f) (age : Old b.size a) :
    Consistent f (insert b a i c ids) := by
  unfold insert
  split
  · exact True.intro
  split
  · rename_i next eq
    obtain ⟨fresh,u⟩ := learned db age eq
    split
    · rename_i empty
      rw [Array.isEmpty_iff.mp empty] at u
      simp [Holds] at u
    have v := extended (i:=i) db u
    exact ⟨v.1,fun l => Nat.lt_of_le_of_lt (fresh l) v.2⟩
  exact True.intro

theorem preserve (p : Consistent f s) (x : Action) : Consistent f (step s x) := by
  cases s with
  | rejected | proved => exact p
  | live b a =>
    cases x with
    | add => exact inserted p.1 p.2
    | del ids =>
      have h := discarded (ids:=ids) p.1
      exact ⟨h.1,h.2.symm ▸ p.2⟩

def batch (s : State) (xs : Array Action) := xs.foldl step s

theorem batch_sound (p : Consistent f s) (xs : Array Action) : Consistent f (batch s xs) := by
  apply Array.foldl_induction (as:=xs) (f:=step) (init:=s) (fun _ t => Consistent f t) p
  exact fun _ _ t => preserve t _

end Schur.Live
