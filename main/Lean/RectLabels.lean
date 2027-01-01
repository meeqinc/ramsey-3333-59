import RectBands
import DenseBatch

/-! At a fixed first row we can minimise a tuple of arbitrary scores.
Taking the five observed labels proves the ordering used in a star.
The tuple need not fit in a machine word. -/
namespace Schur.Join.Rect.Reorder
open Sixteen Fourteen Pentagon Board Profile
variable {F : Edges} {w : Flag} {t u a b : Nat} {f g : Nat → Nat} {r : Ranking} {R : Family}

def Initial (n : Nat) (s z : Nat → Nat) := ∀ i < n, s i = z i
def Before (n : Nat) (s z : Nat → Nat) := ∀ i < n, Initial i s z → s i ≤ z i

theorem tuples (P : Family) (v : Edges → Nat → Nat) (h : ∃ F w, P F w) (n : Nat) :
    ∃ F w, P F w ∧ ∀ E s, P E s → Before n (v F) (v E) := by
  induction n with
  | zero =>
    obtain ⟨F,w,p⟩ := h
    exact ⟨F,w,p,fun _ _ _ _ t => (Nat.not_lt_zero _ t).elim⟩
  | succ n ih =>
    obtain ⟨A,z,p,least⟩ := ih
    obtain ⟨F,w,⟨q,c⟩,k⟩ := minimum (fun E s => P E s ∧ Initial n (v A) (v E))
      (fun E => v E n) ⟨A,z,p,fun _ _ => rfl⟩
    refine ⟨F,w,q,?_⟩
    intro E s l i hi d
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact k _ _ ⟨l,fun a ha => (c a ha).trans (d a ha)⟩
    rw [← c i lt]
    exact least E s l i lt (fun a ha => (c a (Nat.lt_trans ha lt)).trans (d a ha))

theorem First.permute (z : First r u F w) (p : Emb 16 f) (fixed : f 0=0) :
    First r u (moved F 16 f id) (w ∘ f) := by
  have a0 : 0<16 := by decide
  refine ⟨by simpa [fixed] using z.here,?_,?_⟩
  · intro a ha s
    simp only [atSite,wordAt ha,wordAt a0,fixed]
    exact z.lower _ (p.lt _ ha) s
  intro g hg
  simpa only [atSite,word,line a0,fixed,id_eq] using z.columns g hg

def Tie (t n : Nat) (v : Edges → Nat → Nat) (F : Edges) :=
  ∀ f, Auto 16 t f → f 0 = 0 → Before n (v F) (v (moved F 16 f id))

theorem selectTie (d : Stable R) (x : t=U ∨ t=T) (h : Instance R t u F w)
    (r : Ranking) (n : Nat) (v : Edges → Nat → Nat) :
    ∃ E s, Instance R t u E s ∧ First r u E s ∧ Tie t n v E := by
  obtain ⟨A,z,p,b,_⟩ := select d x h r (fun _ => True) (fun _ => 0)
  obtain ⟨E,s,⟨q,c⟩,k⟩ :=
    tuples (fun E s => Instance R t u E s ∧ First r u E s) v ⟨A,z,p,b⟩ n
  exact ⟨E,s,q,c,fun f m fix => k _ _ ⟨q.move d m (stay 14 u),c.permute m.points fix⟩⟩

def supportOnes (F : Edges) (a : Nat) :=
  (List.range 14).filter fun j => F (row a) (col 16 j) == 1
def labels (F : Edges) (t a : Nat) :=
  observed F ((wheel t a 1).map row) (supportOnes F a)

theorem compiled (d : Base F 16 14 t u) (x : t=U ∨ t=T) (ha : a<16)
    (high : Big F 31 (row a) 1) :
    labels F t a ∈ emitList u (supportOnes F a) := by
  rw [emitEq]
  refine Profile.necessary d x ha high (List.Pairwise.filter _ List.nodup_range) ?_
  simp [supportOnes]

theorem relabel (x : t=U ∨ t=T) (fix : f 0=0) :
    labels (moved F 16 f id) t 0 =
      observed F ((wheel t 0 1).map (row ∘ f)) (supportOnes F 0) := by
  have h : supportOnes (moved F 16 f id) 0 = supportOnes F 0 := by
    simp only [supportOnes,line (show 0<16 by decide),fix,id_eq]
  have s := (info x (show 0<16 by decide) (show 1 ∈ [1,2,3] by decide)).2.1
  simp only [labels,observed,h,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i hi
  simp only [line (s _ hi).1,id_eq]

end Schur.Join.Rect.Reorder
