import JoinOrder

/-! The order is allowed to depend only on T, its size, the root and
the colour of the intersection. Both possible receiver charts use the
same order. -/
namespace Schur.Join.Walk
open Sixteen

def order (t n j r : Nat) : List Nat :=
  let a := ordered t n j r
  ((List.range (sectionOf n t r j).length).map (slot a))

def shape (t h : Nat) : List Nat → Bool
  | [a,b,c,d] => word4 t h a b c d
  | [a,b,c,d,e] => word5 t h a b c d e
  | _ => false

def scheme (t n : Nat) : Prop :=
  ∀ r : Fin n, ∀ j : Fin 2, (order t n j r).Perm (sectionOf n t r j) ∧
    shape t (1-j.val) (order t n j r)

instance (t n : Nat) : Decidable (scheme t n) := by unfold scheme; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6144 in
theorem orderOK {t n : Nat} (h : t=U ∨ t=T) (a : n=15 ∨ n=16) :
    scheme t n := by
  rcases h with rfl|rfl <;> rcases a with rfl|rfl <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem diagonal {t a : Nat} (h : t=U ∨ t=T) (ha : a < 16) : paint t a a = 3 := by
  have u : ∀ i : Fin 16, paint t i i = 3 := by
    rcases h with rfl|rfl <;> decide +kernel
  exact u ⟨a,ha⟩

variable {L : List Nat} {n t j r x : Nat} {u : Nat → Nat}

def Agree (t x j : Nat) (L : List Nat) (u : Nat → Nat) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b →
    (paint t a b = 1-j ∧ paint x (u a) (u b) = 0) ∨
    (paint t a b = 2 ∧ paint x (u a) (u b) = 2)

theorem transport (h : t=U ∨ t=T) (a : n=15 ∨ n=16) (small : j < 2) (hr : r < n)
    (ok : Agree t x j (sectionOf n t r j) u) :
    shape x 0 ((order t n j r).map u) := by
  obtain ⟨perm,s⟩ := orderOK h a ⟨r,hr⟩ ⟨j,small⟩
  change (order t n j r).Perm (sectionOf n t r j) at perm
  change shape t (1-j) (order t n j r) at s
  have send (v) (hv : v ∈ order t n j r) (w) (hw : w ∈ order t n j r) :
      (paint t v w = 1-j → paint x (u v) (u w) = 0) ∧
      (paint t v w = 2 → paint x (u v) (u w) = 2) := by
    have b := perm.mem_iff.mp hv
    by_cases e : v = w
    · subst w
      have l := (memSection.mp b).1
      have := diagonal h (by omega : v < 16)
      omega
    have := ok v b w (perm.mem_iff.mp hw) e
    omega
  generalize order t n j r = S at *
  match S with
  | [b,c,d,e] =>
    simp only [shape,word4,Bool.and_eq_true,beq_iff_eq] at s
    simp only [List.map_cons,List.map_nil,shape,word4,Bool.and_eq_true,beq_iff_eq]
    obtain ⟨⟨⟨⟨⟨bc,bd⟩,cd⟩,be⟩,ce⟩,de⟩ := s
    exact ⟨⟨⟨⟨⟨(send b (by simp) c (by simp)).1 bc,(send b (by simp) d (by simp)).2 bd⟩,
      (send c (by simp) d (by simp)).1 cd⟩,(send b (by simp) e (by simp)).2 be⟩,
      (send c (by simp) e (by simp)).2 ce⟩,(send d (by simp) e (by simp)).1 de⟩
  | [b,c,d,e,f] =>
    simp only [shape,word5,word4,last,Bool.and_eq_true,beq_iff_eq] at s
    simp only [List.map_cons,List.map_nil,shape,word5,word4,last,Bool.and_eq_true,beq_iff_eq]
    obtain ⟨⟨⟨⟨⟨⟨bc,bd⟩,cd⟩,be⟩,ce⟩,de⟩,⟨⟨⟨bf,cf⟩,df⟩,ef⟩⟩ := s
    exact ⟨⟨⟨⟨⟨⟨(send b (by simp) c (by simp)).1 bc,(send b (by simp) d (by simp)).2 bd⟩,
      (send c (by simp) d (by simp)).1 cd⟩,(send b (by simp) e (by simp)).2 be⟩,
      (send c (by simp) e (by simp)).2 ce⟩,(send d (by simp) e (by simp)).1 de⟩,
      ⟨⟨⟨(send b (by simp) f (by simp)).1 bf,(send c (by simp) f (by simp)).2 cf⟩,
      (send d (by simp) f (by simp)).2 df⟩,(send e (by simp) f (by simp)).1 ef⟩⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_::_ => contradiction

theorem accept (h : shape t 0 L) (small : ∀ a ∈ L, a < 15) : L ∈ walks t L.length := by
  match L with
  | [a,b,c,d] =>
    exact four (small a (by simp)) (small b (by simp)) (small c (by simp)) (small d (by simp)) h
  | [a,b,c,d,e] =>
    exact five (small a (by simp)) (small b (by simp)) (small c (by simp)) (small d (by simp))
      (small e (by simp)) h
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_::_ => contradiction

theorem receiver (h : t=U ∨ t=T) (a : n=15 ∨ n=16) (small : j < 2) (hr : r < n)
    (ok : Agree t x j (sectionOf n t r j) u) (bound : ∀ v ∈ sectionOf n t r j, u v < 15) :
    (order t n j r).map u ∈ walks x (sectionOf n t r j).length := by
  have p : (order t n j r).Perm (sectionOf n t r j) := (orderOK h a ⟨r,hr⟩ ⟨j,small⟩).1
  have q := accept (transport h a small hr ok) (by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    exact bound b (p.mem_iff.mp hb))
  rwa [List.length_map,p.length_eq] at q
end Schur.Join.Walk
