import HoleStage
import ColumnModels

/-! Replace the two common-colour tests by the local conditions actually
needed in a complete search. The new conditions no longer ask for Big
or Medium. Columns are numbered from 0; the holes are reserved row
indices, not deletions from the final graph. -/
namespace Schur.Join.Rect.Finish
open Sixteen Fourteen Board Slots
open Reorder (Flag Ranking First Second ByHoles One Two)
variable {F : Edges} {t u a : Nat} {w : Flag}

def column (F : Edges) (t u y : Nat) :=
  let R := Slots.entry F 16 14 u y
  let K := inRow F 16 y
  ∃ M ∈ models u (belt 14 u y),
    (∀ i, K i → singleOK M (R i) = true) ∧
    (∀ i, K i → ∀ j, K j → i≠j → bothOK M (R i) (R j) (xInk t i j) = true) ∧
    ∀ B : List Nat, B.Nodup → (∀ i ∈ B, K i) → assign M t R B [] = true

structure Lines (F : Edges) (t u : Nat) : Prop where
  grid : Base F 16 14 t u
  count : ∀ a < 16, rowCount F a = 4 ∨ rowCount F a = 5
  line : ∀ a < 16, Row 14 u (word F 16 a)
  short : ∀ a < 16, rowCount F a = 4 → Path (yInk u) (support 14 (word F 16 a))
  long : ∀ a < 16, rowCount F a = 5 →
    ∃ p ∈ rowList 14 u 5, p.size=14 ∧ Profile.same p F a
  both : ∀ i<16, ∀ j<16, i≠j → Link 14 u (xInk t i j) (word F 16 i) (word F 16 j)
  cap : ∀ j<14, colCount F j ≤ 5
  simultaneous : ∀ j<14, column F t u j

theorem lines (p : Base F 16 14 t u) (h : Common F) : Lines F t u :=
  ⟨p,h.counts,fun _ ha => rowLaw p ha (h.left _ ha) h.right,
    fun _ ha => shapeFour p ha (h.left _ ha),
    fun _ ha => listed p ha (h.left _ ha) h.right,
    fun _ hi _ hj d => pairLaw p hi hj d h.right,fun _ hj => tryOne p hj,
    fun _ hj => allStages p hj (h.right _ hj)⟩

def endOne (F : Edges) (w : Flag) (t : Nat) :=
  (∃ h < 16, ∀ a < 16, w a ↔ a ≠ h) ∧
  (∀ a < 16, w a → rowCount F a = 5) ∧
  ∃ e : Nat → Nat, total (List.range 16) e ≤ 7 ∧
    ∀ a < 16, e a = 0 → fine F t a

def endTwo (F : Edges) (w : Flag) (t : Nat) :=
  (∃ h < 16, ∃ k < 16, h ≠ k ∧ ∀ a < 16, w a ↔ a ≠ h ∧ a ≠ k) ∧
  (∀ a < 16, (w a → rowCount F a = 5) ∧ (¬w a → rowCount F a = 4)) ∧
  (∀ b < 14, 2 ≤ colCount F b) ∧
  ∀ a < 16, screens F t a 11

def EndTest (P : Edges → Flag → Nat → Prop) :=
  ∀ y t, (y,t) ∈ Twin.rectangles → ∃ r : Ranking, ∃ a < 16,
    ∀ E w, Lines E t (named y) → P E w t →
      First r (named y) E w → Second r t a E w → False

theorem byOne (h : EndTest endOne) : ByHoles One := by
  intro y t s
  have x := Reorder.chartType s
  obtain ⟨r,a,ha,q⟩ := h y t s
  refine ⟨r,a,ha,?_⟩
  intro E w d f b
  obtain ⟨g,l,e,k,z⟩ := d.result
  apply q E w (lines d.grid d.shared) _ f b
  refine ⟨g,l,e,k,?_⟩
  intro j hj zero
  obtain ⟨len,v⟩ := z j hj zero
  exact ⟨len,screen d.grid x hj v (by omega),fun _ hc => covered d.grid x hj hc len v⟩

theorem byTwo (h : EndTest endTwo) : ByHoles Two := by
  intro y t s
  obtain ⟨r,a,ha,q⟩ := h y t s
  refine ⟨r,a,ha,?_⟩
  intro E w d f b
  exact q E w (lines d.grid d.shared)
    ⟨d.result.1,d.result.2.1,fun _ hj => (d.result.2.2.1 _ hj).1,
      fun _ hj => (none d.grid (Reorder.chartType s) d.shared d.result hj).2⟩ f b

end Schur.Join.Rect.Finish
