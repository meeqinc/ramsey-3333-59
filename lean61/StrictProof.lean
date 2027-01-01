import StrictChain

/-! Forward translation of the positive-hint stream. We may drop any
clauses. To replay, discard deletions, skip tautological learnt lines,
and choose consecutive, fresh clause numbers. No bound on the gaps
between the original numbers is needed. -/
namespace Schur.Live.Strict
open Std.Sat

def addRow (P : Family) (q : Row) : Family := fun r => r=q ∨ P r

inductive Refutation (L : Nat) : Family → Prop where
  | empty {P} (why : Chain L P (initialBad #[])) : Refutation L P
  | drop {P Q} (sub : ∀ q, Q q → P q) (rest : Refutation L Q) : Refutation L P
  | learn {P} (q : Row) (live : q.isEmpty=false) (size : ∀ i∈q, i<L)
      (why : Taut q ∨ Chain L P (initialBad q))
      (rest : Refutation L (addRow P q)) : Refutation L P

variable {L : Nat} {P : Family} {a : Marks} {b : Store} {F : CNF Nat} {q : Row}

theorem singleton (s : State) (x : Action) : batch s #[x] = step s x := by
  rw [batch,← Array.foldl_toList]
  rfl

theorem pushLine {c : Marks} {ids : Row} (r : replay b a q ids = .done c) :
    batch (.live b a) #[.add b.size q ids] =
      if q.isEmpty then .proved else .live (b.push q) c := by
  simp [singleton,step,insert,r,extend]

theorem renumber (r : Refutation L P) (p : Supports b P)
    (age : Old b.size a) (size : a.size=L) :
    ∃ blocks : List (Array Action), blocks.foldl batch (.live b a) = .proved := by
  induction r generalizing a b with
  | empty why =>
    obtain ⟨ids,c,t,_⟩ := replayable why p (by simp [Taut]) (by simp) age size
    exact ⟨[#[.add b.size #[] ids]],by simp [pushLine t]⟩
  | drop sub _ ih =>
    exact ih (fun q v => p q (sub q v)) age size
  | @learn K q live small why _ ih =>
    by_cases u : Taut q
    · apply ih _ age size
      rintro y (rfl|z) nt
      · contradiction
      exact p y z nt
    have m : Supports (b.push q) (addRow K q) := by
      rintro y h nt
      exact Array.mem_push.mpr (Or.symm (h.imp_right fun ok => p y ok nt))
    obtain ⟨ids,c,t,e,k⟩ := replayable (why.resolve_left u) p u small age size
    have v : Old (b.push q).size c := by
      intro x
      rw [Array.size_push]
      exact Nat.lt_succ_of_le (k x)
    obtain ⟨more,eq⟩ := ih m v e
    refine ⟨#[.add b.size q ids]::more,?_⟩
    simpa only [List.foldl_cons,pushLine t,live,Bool.false_eq_true,ite_false] using eq

def onInput (F : CNF Nat) (q : Row) := q ∈ F.clauses.map encode

theorem accepted (h : Refutation L (onInput F)) :
    ∃ blocks, check F blocks L = true := by
  have m : Supports (initial F) (onInput F) :=
    fun _ e _ => Array.mem_append.mpr (.inr e)
  have u : Old (initial F).size (Array.replicate L 0) := by
    intro l
    simp [stamp,initial,Array.getElem?_replicate]
    split <;> simp <;> omega
  obtain ⟨v,e⟩ := renumber h m u (by simp)
  exact ⟨v,by rw [check,start,e];rfl⟩

theorem sound (h : Refutation L (onInput F)) : CNF.Unsat F := by
  obtain ⟨v,e⟩ := accepted h
  exact check_sound e

open Encoding Encoding.Augmented
theorem certified {n fuel mode : Nat} {M : Mat} {B : List Choice}
    (t : build n (domains (reduce n fuel M)) B mode = some F)
    (h : Refutation L (onInput F)) : Accept n M B := by
  obtain ⟨v,e⟩ := accepted h
  exact ⟨mode,fuel,L,v,F,t,e⟩

end Schur.Live.Strict
