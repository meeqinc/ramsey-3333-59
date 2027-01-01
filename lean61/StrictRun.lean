import StrictRead
import SourceCheck

/-! Run an abstract positive-hint checker with a sparse table and a
single cell per variable. The generator of the stream and its division
into buffers are immaterial to the implication proved below. -/
namespace Schur.Live.Strict
open Std.Sat Encoding Encoding.Augmented

def putAt (b : Data) (i : Nat) (q : Row) : Data := fun j => if j=i then q else b j
def eraseAll (b : Data) (ids : Row) : Data := fun j => if ids.contains j then #[] else b j

def run (L : Nat) (b : Data) : List Action → Bool
  | [] => false
  | .del z :: R => run L (eraseAll b z) R
  | .add i q ids :: R => addition L b q ids && (q.isEmpty || run L (putAt b i q) R)

def lookup (F : CNF Nat) : Data := fun i => (initial F)[i]?.getD #[]

variable {b : Data} {F : CNF Nat} {L i : Nat} {R : List Action} {z q : Row}

theorem erased : ∀ v, contents (eraseAll b z) v → contents b v := by
  rintro v ⟨a,j,h⟩
  unfold eraseAll at h
  split at h
  · subst v;contradiction
  exact ⟨a,j,h⟩

theorem stored : ∀ v, contents (putAt b i q) v → addRow (contents b) q v := by
  rintro v ⟨a,j,h⟩
  unfold putAt at h
  split at h
  · exact .inl h.symm
  exact .inr ⟨a,j,h⟩

theorem proofOfRun (h : run L b R = true) : Refutation L (contents b) := by
  induction R generalizing b with
  | nil => contradiction
  | cons z R ih =>
    cases z with
    | del ids => exact .drop erased (ih h)
    | add i q ids =>
      rw [run,Bool.and_eq_true,Bool.or_eq_true] at h
      obtain ⟨r,v⟩ := h
      obtain ⟨bound,x⟩ := checked r
      by_cases e : q.isEmpty=true
      · have u := Array.isEmpty_iff.mp e
        subst q
        exact .empty (x.resolve_left (by simp [Taut]))
      exact .learn q (Bool.eq_false_iff.mpr e) bound x (.drop stored (ih (v.resolve_left e)))

theorem source : ∀ v, contents (lookup F) v → onInput F v := by
  rintro v ⟨a,j,h⟩
  unfold lookup at h
  cases e : (initial F)[j]? with
  | none =>
    rw [e] at h
    change #[]=v at h
    subst v;contradiction
  | some q =>
    rw [e] at h
    change q=v at h
    subst v
    have m := Array.mem_iff_getElem?.mpr ⟨j,e⟩
    rcases Array.mem_append.mp m with u|u
    · simp at u;subst q;contradiction
    exact u

theorem translated (h : run L (lookup F) R = true) :
    ∃ blocks, Live.check F blocks L = true :=
  accepted (.drop source (proofOfRun h))

theorem refuted {M : Mat} {B : List Choice} {mode fuel : Nat}
    (k : build 59 (domains (reduce 59 fuel M)) B mode = some F)
    (h : run L (lookup F) R = true) : Join.Source.Refuted M B :=
  .inr (certified k (.drop source (proofOfRun h)))

end Schur.Live.Strict
