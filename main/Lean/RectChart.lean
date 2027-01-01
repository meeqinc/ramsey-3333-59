import RectTint

/-! A local set of neighbours of a vertex has to occur in one of
the classified three-colour charts. All tests below are on numbered
vertices of the restricted graph, not of an assumed 59-vertex graph. -/
namespace Schur.Join.Rect
open Sixteen Fourteen TriangleTree Board
variable {V P L S : List Nat} {E : Edges} {c n t r x : Nat} {f w : Nat → Nat}

def Fits (E : Edges) (S : List Nat) (c n t : Nat) :=
  ∃ g : Nat → Nat, (∀ a ∈ S, g a < n) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → g a ≠ g b) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → E a b = skip c (paint t (g a) (g b))

def Big (E : Edges) (m x c : Nat) :=
  ∃ t, (t=U ∨ t=T) ∧ Fits E (nbr E (List.range m) x c) c 16 t

def Medium (E : Edges) (m x c : Nat) :=
  ∀ A : List Nat, A.Nodup → A ⊆ nbr E (List.range m) x c → A.length ≤ 14 →
    ∃ j < 651, Fits E A c 14 (named j)

theorem enlarge (g : Good E V P) (d : S.Nodup) (h : S ⊆ V)
    (small : S.length ≤ 14) (large : 14 ≤ V.length) :
    ∃ W, S ⊆ W ∧ W.length=14 ∧ Good E W P := by
  have u := front_perm d g.vertices h
  have l := u.length_eq
  let W := (front S V).take 14
  have sub := List.take_sublist 14 (front S V)
  refine ⟨W,?_,by simp [W,l,large],Mixed.subset g (sub.nodup (u.nodup_iff.mpr g.vertices))
    (fun _ hx => u.mem_iff.mp (sub.subset hx))⟩
  unfold W front
  rw [List.take_append,List.take_of_length_le small]
  exact List.subset_append_left _ _

def Ink (c : Nat) := (List.range 4).erase c
theorem ink (hc : c < 4) : (Ink c).length=3 ∧ skip c 0 ∈ Ink c ∧ skip c 1 ∈ Ink c ∧
    skip c 0 ≠ skip c 1 ∧ ∀ u ∈ Ink c, skip c (relabel (skip c 0) (skip c 1) u) = u := by
  have : c=0 ∨ c=1 ∨ c=2 ∨ c=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;>
    simp [Ink,List.range_succ,skip,relabel] <;> grind

theorem fits (g : Good E V (Ink c)) (hc : c < 4)
    (p : Placed E V (skip c 0) (skip c 1) t n w)
    (sub : S.map f ⊆ V) (ne : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a ≠ f b) :
    Fits (pull E f) S c n t := by
  have hit (x) : ∃ y, x ∈ S → y<n ∧ w y = f x := by
    by_cases h : x ∈ S
    · obtain ⟨y,r⟩ := p.covers _ (sub (List.mem_map_of_mem h))
      exact ⟨y,fun _ => r⟩
    exact ⟨0,fun u => (h u).elim⟩
  let u := fun x => Classical.choose (hit x)
  have eu : ∀ a ∈ S, u a < n ∧ w (u a) = f a := fun a => Classical.choose_spec (hit a)
  have dist (a) (ha : a ∈ S) (b) (hb : b ∈ S) (e : a ≠ b) : u a ≠ u b := by
    intro h
    exact ne a ha b hb e (((eu _ ha).2.symm.trans (congrArg w h)).trans (eu _ hb).2)
  refine ⟨u,fun _ h => (eu _ h).1,dist,?_⟩
  intro a ha b hb e
  have l := p.colour _ _ (eu _ ha).1 (eu _ hb).1 (dist a ha b hb e)
  rw [(eu _ ha).2,(eu _ hb).2] at l
  rw [← l]
  exact ((ink hc).2.2.2.2 _ (g.uses _ (sub (List.mem_map_of_mem ha))
    _ (sub (List.mem_map_of_mem hb)) (ne a ha b hb e))).symm

end Schur.Join.Rect
