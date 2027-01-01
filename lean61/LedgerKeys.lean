import SourceVariable

/-! Coverage for the five families of SAT inputs. A key includes
the actual Z size in the variable-size problems. W is forced by it.
The order of the stream, labels of formulas and counts are irrelevant. -/
namespace Schur.Join.Source.Ledger
open Board
abbrev Key := Nat × Nat × Nat × Nat × Nat

def solo : List Key := Contact.placements.map fun (e,y,a) => (16,e,y,a,14)
def four : List Key := (Orbit.finalCases 4).map fun (e,a,d) => (4,e,a,d,14)

def sizes (m : Tables) (b : Nat) : List Nat :=
  (List.range 17).filter fun z =>
    let w := 59 - firstW m z
    decide (z ≤ b ∧ firstW m z + w = 59 ∧ z ≤ 16 ∧ w ≤ 16 ∧ 10 ≤ z ∧ 10 ≤ w)

def five : List Key := (Orbit.finalCases 5).flatMap fun (e,a,d) =>
  (sizes (Orbit.decode e) 14).map fun z => (5,e,a,d,z)

def marked (n : Nat) : List Key :=
  ((List.range 5918).filter (Marked.belongs n)).flatMap fun e =>
    (sizes (Marked.dest e) (if n=15 then 14 else 16)).map fun z => (6,e,0,0,z)

def prior (a b : Key) : Bool :=
  let (t,e,x,y,z) := a
  let (u,f,v,w,h) := b
  if t != u then decide (t < u)
  else if e != f then decide (e < f)
  else if x != v then decide (x < v)
  else if y != w then decide (y < w)
  else decide (z ≤ h)

def same (actual wanted : List Key) : Bool :=
  actual.mergeSort prior == wanted.mergeSort prior

theorem complete {actual wanted : List Key} (ok : same actual wanted = true) :
    wanted.Perm actual := by
  have eq : actual.mergeSort prior = wanted.mergeSort prior := beq_iff_eq.mp ok
  have h := List.mergeSort_perm actual prior
  rw [eq] at h
  exact (List.mergeSort_perm wanted prior).symm.trans h

variable {e a d z w n b : Nat} {m : Tables}

theorem size (l : ValidSize m z w) (u : z ≤ b) : z ∈ sizes m b := by
  obtain ⟨p,q,r,s,t⟩ := l
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (by omega),decide_eq_true (by omega)⟩

theorem needSolo (p : (e,a,d) ∈ Contact.placements) : (16,e,a,d,14) ∈ solo :=
  List.mem_map.mpr ⟨(e,a,d),p,rfl⟩

theorem needFour (p : (e,a,d) ∈ Orbit.finalCases 4) : (4,e,a,d,14) ∈ four :=
  List.mem_map.mpr ⟨(e,a,d),p,rfl⟩

theorem needFive (p : (e,a,d) ∈ Orbit.finalCases 5) (l : ValidSize (Orbit.decode e) z w)
    (u : z ≤ 14) : (5,e,a,d,z) ∈ five :=
  List.mem_flatMap.mpr ⟨(e,a,d),p,List.mem_map.mpr ⟨z,size l u,rfl⟩⟩

theorem needMarked (p : Marked.belongs n e) (l : ValidSize (Marked.dest e) z w)
    (u : n=15 → z ≤ 14) : (6,e,0,0,z) ∈ marked n := by
  have bound : e < 5918 := by
    unfold Marked.belongs at p
    split at p <;> have := of_decide_eq_true p <;> omega
  have q : z ≤ (if n=15 then 14 else 16) := by
    split
    · exact u ‹n=15›
    exact l.2.1
  exact List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨List.mem_range.mpr bound,p⟩,
    List.mem_map.mpr ⟨z,size l q,rfl⟩⟩
end Schur.Join.Source.Ledger
