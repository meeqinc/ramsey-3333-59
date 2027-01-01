import DenseArc

/-! What a partial rectangle can assert about high rows and low
columns. The assigned positions may be in any order, and different
failed rows may have been detected at different stages. -/
namespace Schur.Join.Rect.Profile
open Reorder Board Sixteen Pentagon Slots
variable {F : Edges} {t u a b c i : Nat} {A B : List Nat}

def FitsStage (F : Edges) (t u a : Nat) (A : List Nat) : Prop :=
  ∃ z ∈ emitList u (supportOnes F a), ∀ i<5,
    let b := nth (wheel t a 1) i
    b ∈ A → nth z i = tag F a b

theorem possible (d : Base F 16 14 t u) (x : t=U ∨ t=T)
    (ha : a<16) (high : Big F 31 (row a) 1) (A : List Nat) :
    FitsStage F t u a A :=
  ⟨_,compiled d x ha high,fun _ h _ => tagAt d x ha h rfl⟩

def used (F : Edges) (A : List Nat) (b : Nat) :=
  total A fun a => if F (row a) (col 16 b) = 1 then 1 else 0

theorem partialCount (d : Base F 16 14 t u) (order : (A++B).Perm (List.range 16))
    (hb : b<14) :
    used F A b ≤ colCount F b ∧ colCount F b ≤ used F A b + B.length := by
  let v (a) := if F (row a) (col 16 b) = 1 then 1 else 0
  have e : colCount F b = used F A b + used F B b := by
    have z : colCount F b = total (List.range 16) v := by
      apply total_eq
      intro a ha
      have r := List.mem_range.mp ha
      have k := bit_symm d.good 1 _ (List.mem_range.mpr (colLt hb 16)) _
        (List.mem_range.mpr (rowLt r 14))
      rw [k]
      simp [bit,outsideRow r,v]
    rw [z,← permTotal order v]
    simp [used,total,v]
  have l : used F B b ≤ total B (fun _ => 1) := by
    apply total_le
    intro a _
    split <;> omega
  simp only [total_const,Nat.mul_one] at l
  omega

def poor (F : Edges) (A B : List Nat) (b : Nat) :=
  if used F A b + B.length < 4 then 1 else 0

def Failed (F : Edges) (t u : Nat) (bad : Nat → Nat) :=
  ∀ a < 16, bad a = 0 ∨ (bad a = 1 ∧ ∃ A, ¬ FitsStage F t u a A)

theorem down {a b c d : Nat} (h : Budget a b) (i : c≤a) (j : d≤b) : Budget c d := by
  unfold Budget at *
  omega

theorem side (d : Base F 16 14 t u) (x : t=U ∨ t=T) (z : Weights F)
    (order : (A++B).Perm (List.range 16)) {bad : Nat → Nat} (f : Failed F t u bad) :
    (∀ a<16, bad a = 1 → rowCount F a = 5) ∧
    (∀ b<14, used F A b ≤ 5 ∧ 3 ≤ used F A b + B.length) ∧
    Budget (total (List.range 16) bad) (total (List.range 14) (poor F A B)) := by
  obtain ⟨l,q,r,s,b,_⟩ := z
  have v (a) (ha : a<16) (k : bad a = 1) : l a = 1 ∧ rowCount F a = 5 := by
    obtain ⟨_,C,h⟩ := (f a ha).resolve_left (by omega)
    exact (r _ ha).resolve_left (fun y => h (possible d x ha y.2 C))
  refine ⟨fun a ha h => (v a ha h).2,?_,down b (total_le ?_) (total_le ?_)⟩
  · intro j hj
    obtain ⟨p,m⟩ := partialCount d order hj
    have := s _ hj
    omega
  · intro i hi
    rcases f i (List.mem_range.mp hi) with e|⟨e,_⟩
    · omega
    exact Nat.le_of_eq (e.trans (v _ (List.mem_range.mp hi) e).1.symm)
  intro j hj
  have l' := List.mem_range.mp hj
  have m := (partialCount d order l').2
  have z' := s _ l'
  unfold poor
  split <;> omega

theorem bounds {a b} (h : Budget a b) :
    a ≤ 5 ∧ b ≤ 5 ∧ (a<5 ∨ b≤2) ∧ (b<5 ∨ a≤2) := by
  unfold Budget at *
  omega

end Schur.Join.Rect.Profile
