import CrestPlace
import Charge

/-! A further six vertices suffice in the two exceptional alignments.
They are selected independently of all chart coordinates. -/
namespace Schur.Crest
open Wing Charge PentStar
variable {E : Edges} {V : List Nat} {z r k : Nat}

structure Tail (E : Edges) (V : List Nat) (z r : Nat) (e : Nat → Nat) : Prop where
  at38 : e 38=z
  member : ∀ i, 38≤i → i<45 → e i ∈ leftArm E V r
  distinct : ∀ i j, 38≤i → i<j → j<45 → e i≠e j
  colour : ∀ i, 39≤i → i<45 → E z (e i)=anchor i

structure Three (E : Edges) (Z : List Nat) (z k : Nat) (a : Nat → Nat) : Prop where
  mem : ∀ i, i<3 → a i ∈ Z
  ne : ∀ i, i<3 → a i ≠ z
  col : ∀ i, i<3 → E z (a i)=k
  inj : ∀ i j, i<j → j<3 → a i ≠ a j

theorem threeMore (d : Base E V z r) (hk : k ∈ colours.erase 1) :
    ∃ a, Three E (leftArm E V r) z k a := by
  have g := d.side.good.neighbors d.side.rowMem 1
  have m := reverseNbr d.side.good d.side.centre d.side.row
  let L := nbr E (leftArm E V r) z k
  have nd : L.Nodup := (g.neighbors m k).vertices
  have n : 3≤L.length := by
    have h := (threeDegree g (by decide) hk m).2
    rw [degree_list g k z m] at h
    have b := d.enough
    change (leftArm E V r).length ≤ 11+L.length at h
    omega
  let a := fun i => if l : i<L.length then L[i] else z
  have active (i) (h : i<3) : a i ∈ L := by
    unfold a
    rw [dite_eq_left (by omega : i<L.length)]
    exact List.getElem_mem _
  refine ⟨a,fun i h => ((nbr_mem g).mp (active i h)).1,
    fun i h => ((nbr_mem g).mp (active i h)).2.1,
    fun i h => ((nbr_mem g).mp (active i h)).2.2,?_⟩
  intro i j ij hj
  unfold a
  rw [dite_eq_left (by omega : i<L.length),dite_eq_left (by omega : j<L.length)]
  exact fun u => (Nat.ne_of_lt ij) (nd.getElem_inj.mp u)

theorem pickTail (d : Base E V z r) : ∃ e, Tail E V z r e := by
  obtain ⟨a,x⟩ := threeMore d (by decide : 0 ∈ colours.erase 1)
  obtain ⟨b,y⟩ := threeMore d (by decide : 2 ∈ colours.erase 1)
  let e := fun i => if i=38 then z else if i<42 then a (i-39) else b (i-42)
  have col (i) (l : 39≤i) (h : i<45) : E z (e i) = anchor i := by
    unfold e anchor
    rw [ite_eq_right (by omega : i≠38)]
    split
    · exact x.col _ (by omega)
    exact y.col _ (by omega)
  refine ⟨e,rfl,?_,?_,col⟩
  · intro i l h
    unfold e
    split
    · exact reverseNbr d.side.good d.side.centre d.side.row
    split
    · exact x.mem _ (by omega)
    exact y.mem _ (by omega)
  intro i j l ij hj
  unfold e
  rw [ite_eq_right (by omega : j≠38)]
  split
  · split
    · exact Ne.symm (x.ne _ (by omega))
    exact Ne.symm (y.ne _ (by omega))
  by_cases h : i<42
  · rw [ite_eq_left h]
    split
    · exact x.inj _ _ (by omega) (by omega)
    intro eq
    have u := x.col (i-39) (by omega)
    rw [eq,y.col _ (by omega)] at u
    contradiction
  rw [ite_eq_right h,ite_eq_right (by omega : ¬j<42)]
  exact y.inj _ _ (by omega) (by omega)

end Schur.Crest
