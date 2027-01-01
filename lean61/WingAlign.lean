import WingTile

/-! Use independent chart automorphisms to identify common slots.
We allow both orientations, including when both charts have type T. -/
namespace Schur.Wing
open Sixteen
variable {E : Edges} {A B : List Nat} {f g : Nat → Nat}
variable {x t : Nat}

def orders (r : Fin 5 → Fin 5) :=
  [0,(r 0).val+1,(r 1).val+1,(r 2).val+1,(r 3).val+1,(r 4).val+1]

theorem ringRead (r : Fin 5 → Fin 5) (j : Nat) (lo : 1≤j) (hi : j≤5)
    (eq : ∀ i : Fin 5, g (i.val+1) = f ((r i).val+1)) :
    g j = f ((orders r)[j]?.getD 0) := by
  have z : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases z with rfl|rfl|rfl|rfl|rfl
  · exact eq 0
  · exact eq 1
  · exact eq 2
  · exact eq 3
  exact eq 4

theorem joinRims (a : Tile E A false t f) (b : Tile E B true x g)
    (matchesOn : ∀ i : Fin 5, ∃ j : Fin 5, g (i.val+1) = f (j.val+1)) :
    ∃ d ∈ rotations t x, ∃ f' g', Tile E A false t f' ∧ Tile E B true x g' ∧
      f' 0 = f 0 ∧ g' 0 = g 0 ∧
      ∀ i, 1≤i → i≤5 → g' i = f' ((i-1+d)%5+1) := by
  let r := fun i => Classical.choose (matchesOn i)
  have same (i : Fin 5) : g (i.val+1) = f ((r i).val+1) :=
    Classical.choose_spec (matchesOn i)
  have link (i j : Fin 5) (ij : i ≠ j)
      (edge : paint U (i.val+1) (j.val+1) = 1) :
      paint U ((r i).val+1) ((r j).val+1) = 1 := by
    have ne : r i ≠ r j := by
      intro eq
      exact b.inj (i.val+1) (j.val+1) (by omega) (by omega) (by omega)
        (by rw [same i,same j,eq])
    apply (a.equiv _ _ ne).mp
    rw [←same i,←same j]
    exact (b.equiv _ _ ij).mpr edge
  have ord : orders r ∈ wheels := ringOrders (r 0) (r 1) (r 2) (r 3) (r 4)
    (link 0 1 (by decide) (by decide)) (link 1 2 (by decide) (by decide))
    (link 2 3 (by decide) (by decide)) (link 3 4 (by decide) (by decide))
    (link 4 0 (by decide) (by decide))
  obtain ⟨p,hp,q,hq,d,hd,c⟩ := coordinate a.chart b.chart ord
  refine ⟨d,hd,_,_,a.move hp,b.move hq,congrArg f (motion a.chart hp).1,
    congrArg g (motion b.chart hq).1,?_⟩
  intro i lo hi
  obtain ⟨l,u⟩ := (motion b.chart hq).2.1 i lo hi
  exact (ringRead r _ l u same).trans (congrArg f (c i lo hi))

end Schur.Wing
