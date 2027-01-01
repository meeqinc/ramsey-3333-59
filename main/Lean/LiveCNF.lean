import LiveStore
import Std.Tactic.BVDecide.LRAT

/-! A certificate can be split into arbitrary blocks of actions.
The meaning of the checks is independent of the parser: any sequence
leading to 'proved' refutes the very CNF used for initialisation. -/
namespace Schur.Live
open Std.Sat

def literal (p : Literal Nat) := 2*(p.1+1) + (if p.2 then 0 else 1)
def encode (q : CNF.Clause Nat) : Row := (q.literals.map literal).toArray
def initial (F : CNF Nat) : Store := #[#[]] ++ F.clauses.map encode
def start (F : CNF Nat) (limit : Nat := 131072) : State :=
  .live (initial F) (Array.replicate limit 0)
def success : State → Bool
  | .proved => true
  | _ => false
def check (F : CNF Nat) (blocks : List (Array Action)) (limit : Nat := 131072) :=
  success (blocks.foldl batch (start F limit))

variable {f : Model} {F : CNF Nat} {s : State} {blocks : List (Array Action)} {limit : Nat}

theorem encode_sound {q : CNF.Clause Nat} (p : q.eval f = true) : Holds f (encode q) := by
  rw [CNF.Clause.eval,List.any_eq_true] at p
  obtain ⟨⟨i,b⟩,v,e⟩ := p
  have val : f i = b := beq_iff_eq.mp e
  refine ⟨literal (i,b),?_,?_⟩
  · simp only [encode,List.mem_toArray,List.mem_map]
    exact ⟨_,v,rfl⟩
  cases b
  · have a : (2*(i+1)+1)/2-1=i := by omega
    simp [TrueLit,literal,a,val]
  · have b : 2*(i+1)%2=0 := by omega
    simp [TrueLit,literal,b,val]

theorem initial_sound (p : CNF.eval f F = true) : Active (initial F) f := by
  intro c m ok
  unfold initial at m
  rcases Array.mem_append.mp m with h|h
  · simp at h
    simp [h] at ok
  obtain ⟨q,hq,rfl⟩ := Array.mem_map.mp h
  apply encode_sound
  unfold CNF.eval at p
  exact Array.all_eq_true_iff_forall_mem.mp p _ hq

theorem start_sound (p : CNF.eval f F = true) : Consistent f (start F limit) := by
  refine ⟨initial_sound p,?_⟩
  intro l
  simp [stamp,initial,Array.getElem?_replicate]
  split <;> simp <;> omega

theorem chunks (p : Consistent f s) : Consistent f (blocks.foldl batch s) := by
  induction blocks generalizing s with
  | nil => exact p
  | cons x xs ih => exact ih (batch_sound p x)

theorem check_sound (p : check F blocks limit = true) : CNF.Unsat F := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro sat
  have h := chunks (blocks:=blocks) (start_sound (limit:=limit) sat)
  unfold check at p
  cases e : blocks.foldl batch (start F limit) <;> rw [e] at p h
  · contradiction
  · contradiction
  exact h

end Schur.Live
