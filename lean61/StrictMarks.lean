import LiveCompile

/-! In the positive-hint checker, compare the false literals of one
propagation with the stamped array. An epoch may be reused as a bound,
but it must not yet have been written into the array when we start. -/
namespace Schur.Live.Strict

abbrev Family := Row → Prop
abbrev Bad := Nat → Prop

def plus (D : Bad) (x l : Nat) := l=x ∨ D l
def initialBad (q : Row) (l : Nat) := l∈q

structure Tracks (L e : Nat) (a : Marks) (D : Bad) : Prop where
  length : a.size=L
  clean : Clean e a
  here : ∀ l, stamp a l=e ↔ D l

variable {L e i l j : Nat} {a : Marks} {D : Bad} {q : Row} {s : List Nat}

theorem Tracks.new (h : Tracks L e a D) (hi : i<L) :
    Tracks L e (mark e a i) (plus D i) := by
  have small : i < a.size := by rw [h.length];exact hi
  have eq (j) : stamp (mark e a i) j = if i=j then e else stamp a j := by
    simp [mark,stamp,Array.getElem?_setIfInBounds,small]
    split <;> rfl
  refine ⟨by simp [mark,h.length],?_,?_⟩
  · intro j
    rw [eq]
    split
    · omega
    exact h.clean j
  intro j
  rw [eq]
  by_cases z : i=j
  · simp [plus,z]
  simp [plus,z,Ne.symm z,h.here]

theorem Tracks.transport {R : Bad} (h : Tracks L e a D) (m : ∀ i, D i ↔ R i) :
    Tracks L e a R := ⟨h.length,h.clean,fun i => (h.here i).trans (m i)⟩

theorem Tracks.many (h : Tracks L e a D) (r : ∀ i∈s, i<L) :
    Tracks L e (s.foldl (mark e) a) (fun i => i∈s ∨ D i) := by
  induction s generalizing D a with
  | nil => exact h.transport (by simp)
  | cons i s ih =>
    have g := ih (h.new (r _ List.mem_cons_self)) (fun j k => r _ (List.mem_cons_of_mem i k))
    exact g.transport (by intro j;simp only [List.mem_cons,plus];grind)

theorem beginLine (h : Old e a) (size : a.size=L) (r : ∀ i∈q, i<L) :
    Tracks L e (deny e a q) (initialBad q) := by
  have t : Tracks L e a (fun _ => False) :=
    ⟨size,fun i => Nat.le_of_lt (h i),fun i => iff_false_intro (Nat.ne_of_lt (h i))⟩
  have u := t.many (s:=q.toList) (by simpa using r)
  rw [Array.foldl_toList] at u
  exact u.transport (by simp [initialBad])

theorem unseen (h : Tracks L e a D) (r : ∀ x∈s, D x) :
    s.foldl (visit e a) j = j := by
  induction s generalizing j with
  | nil => rfl
  | cons x s ih =>
    rw [List.foldl_cons,ih (fun _ t => r _ (List.mem_cons_of_mem _ t))]
    simp [visit,(h.here x).mpr (r _ List.mem_cons_self)]

theorem conflict (h : Tracks L e a D) (r : ∀ x∈q, D x) (n : q.isEmpty=false) :
    useRow e a q = .done a := by
  have z := unseen (j:=0) (s:=q.toList) h (by simpa using r)
  rw [Array.foldl_toList] at z
  simp [useRow,n,scan,z]

theorem propagate {p r : List Nat} (h : Tracks L e a D)
    (k : ∀ x∈p, D x) (v : ¬D l) (u : ∀ x∈r, D x) :
    useRow e a (p++l::r).toArray = .more (mark e a (flip l)) := by
  have z : scan e a (p++l::r).toArray = l+2 := by
    rw [scan,← Array.foldl_toList]
    simp only [List.foldl_append,List.foldl_cons,unseen h k,unseen h u]
    have ne := mt (h.here l).mp v
    simp [visit,ne]
  have b : (p++l::r).toArray.isEmpty=false := by simp
  simp [useRow,b,z]

end Schur.Live.Strict
