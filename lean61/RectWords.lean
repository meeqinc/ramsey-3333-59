import RectSlots

/-! The word and pair restrictions common to the rectangular tests.
The assertion about a four-point support uses a single simultaneous
placement, not just absence of a monochromatic triangle. -/
namespace Schur.Join.Rect.Slots
open Sixteen Board

def support (m : Nat) (v : Nat → Nat) := (List.range m).filter (fun i => v i == 0)
def belt (m u y : Nat) := (List.range m).filter (fun j => j != y && yInk u y j == 0)
def word (F : Edges) (n a b : Nat) := F (row a) (col n b)

structure Row (m u : Nat) (v : Nat → Nat) : Prop where
  value : ∀ i < m, v i < 4
  independent : ∀ i < m, ∀ j < m, i ≠ j → v i = v j → yInk u i j ≠ v i
  shape : 0 ∈ singles u (support m v)
  localAt : ∀ i < m, v i = 0 → code (belt m u i) v ∈ singles u (belt m u i)

structure Link (m u c : Nat) (v w : Nat → Nat) : Prop where
  crossing : ∀ i < m, v i = c → w i ≠ c
  anchor : ∀ i < m, v i = 0 → w i = 0 →
    (code (belt m u i) v,code (belt m u i) w,c) ∈ doubles u (belt m u i)

variable {F : Edges} {m n u t a b i : Nat}
theorem outsideRow (ha : a<n) (i : Nat) : row a ≠ col n i := by unfold row col;omega
theorem different (h : a≠b) : row a ≠ row b := by unfold row;omega

theorem zeros (ha : a<n) :
    (support m (word F n a)).length = acrossRow F n m a 0 := by
  suffices ∀ s : List Nat, (s.filter (fun i => word F n a i == 0)).length =
      total s (fun i => bit F 0 (row a) (col n i)) from this _
  intro s
  induction s with
  | nil => rfl
  | cons i s ih =>
    by_cases e : F (row a) (col n i) = 0 <;>
      simp [bit,outsideRow ha,word,e] at ih ⊢ <;> omega

theorem zeroCode {s : List Nat} {v : Nat → Nat} (h : ∀ i ∈ s, v i = 1) : code s v = 0 := by
  unfold code
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.foldl_cons,h i (by simp)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

variable (p : Base F n m t u)
include p

theorem columnScene (hi : i<m) :
    Scene F (nbr F (List.range (size n m)) (col n i) 0) n m u (belt m u i) := by
  have val (j) (hj : j ∈ belt m u i) : j<m ∧ yInk u i j = 0 :=
    ⟨List.mem_range.mp (List.mem_filter.mp hj).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2).2⟩
  have notSelf (j) (hj : j ∈ belt m u i) (hj' : j≠i) :
      col n j ∈ nbr F (List.range (size n m)) (col n i) 0 := by
    have z := val j hj
    refine (nbr_mem p.good).mpr ⟨List.mem_range.mpr (colLt z.1 _),by unfold col;omega,?_⟩
    exact (p.cols _ _ hi z.1 (Ne.symm hj')).trans z.2
  refine ⟨List.filter_sublist.nodup List.nodup_range,fun j hj => (val _ hj).1,?_,p.cols⟩
  intro j hj
  exact notSelf j hj (bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hj).2).1)

theorem hasRow (ha : a<n) (hi : i<m) (z : word F n a i = 0) :
    row a ∈ nbr F (List.range (size n m)) (col n i) 0 := by
  have a' := List.mem_range.mpr (rowLt ha m)
  have i' := List.mem_range.mpr (colLt hi n)
  exact (nbr_mem p.good).mpr ⟨a',outsideRow ha _,
    (p.good.symm _ i' _ a').trans z⟩

theorem rowShape (ha : a<n) (big : Big F (size n m) (row a) 0) :
    0 ∈ singles u (support m (word F n a)) := by
  let s := support m (word F n a)
  have hi (i) (h : i ∈ s) : i<m := List.mem_range.mp (List.mem_filter.mp h).1
  have sc : Scene F (nbr F (List.range (size n m)) (row a) 0) n m u s := by
    refine ⟨List.filter_sublist.nodup List.nodup_range,hi,?_,p.cols⟩
    intro i h
    exact (nbr_mem p.good).mpr ⟨List.mem_range.mpr (colLt (hi _ h) n),
      Ne.symm (outsideRow ha i),beq_iff_eq.mp (List.mem_filter.mp h).2⟩
  have zv : 0 ∈ List.range (size n m) := List.mem_range.mpr (by unfold size;omega)
  have e : 0 ∈ nbr F (List.range (size n m)) (row a) 0 :=
    (nbr_mem p.good).mpr ⟨zv,by unfold row;omega,
      (p.good.symm _ (List.mem_range.mpr (rowLt ha m)) _ zv).trans (p.toRows _ ha)⟩
  have r := one sc big e (fun _ _ => by unfold col; omega)
  rw [zeroCode (fun i h => p.toCols _ (hi i h))] at r
  exact r

theorem rowLaw (ha : a<n) (big : Big F (size n m) (row a) 0)
    (right : ∀ i<m, Big F (size n m) (col n i) 0) : Row m u (word F n a) := by
  have a' := List.mem_range.mpr (rowLt ha m)
  refine ⟨fun i hi => List.mem_range.mp (p.good.uses _ a' _
    (List.mem_range.mpr (colLt hi n)) (outsideRow ha i)),?_,rowShape p ha big,?_⟩
  · intro i hi j hj ne eq
    have nc : col n i ≠ col n j := by unfold col;omega
    have z := p.good.triangle _ a' _ (List.mem_range.mpr (colLt hi n)) _
      (List.mem_range.mpr (colLt hj n)) (outsideRow ha i) (outsideRow ha j) nc eq
    intro e
    exact z ((p.cols _ _ hi hj ne).trans e)
  intro i hi z
  exact one (columnScene p hi) (right _ hi) (hasRow p ha hi z) (fun j _ => outsideRow ha j)

theorem pairLaw (ha : a<n) (hb : b<n) (ne : a≠b)
    (right : ∀ i<m, Big F (size n m) (col n i) 0) :
    Link m u (xInk t a b) (word F n a) (word F n b) := by
  have eq : F (row a) (row b) = xInk t a b := p.rows _ _ ha hb ne
  rw [← eq]
  constructor
  · intro i hi e
    exact p.good.triangle _ (List.mem_range.mpr (rowLt ha m)) _
      (List.mem_range.mpr (rowLt hb m)) _ (List.mem_range.mpr (colLt hi n))
      (different ne) (outsideRow ha i) (outsideRow hb i) e.symm
  intro i hi z w
  exact two (columnScene p hi) (right _ hi)
    (hasRow p ha hi z) (fun j _ => outsideRow ha j)
    (hasRow p hb hi w) (fun j _ => outsideRow hb j) (different ne)

end Schur.Join.Rect.Slots
