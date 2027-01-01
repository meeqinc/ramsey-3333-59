import RippleEnd
import CrestApply
import CrestCover
import FiniteWindow

/-! Unconditional order-61 exclusion, including all finite subproofs.
The Schur consequence also uses parity in the six-colour step. -/
namespace Schur.Crest

theorem noTriple {E : Edges} {V P : List Nat} {z r i j k : Nat}
    (g : Good E V P) (p : P.length=4)
    (zv : z∈V) (jp : j∈P) (rz : r∈nbr E V z j)
    (hz : deg E V j z=16) (hr : 14≤deg E V j r)
    (ip : i∈P) (kp : k∈P) (ji : j≠i) (jk : j≠k) (ik : i≠k)
    (hi : deg E V i r=16) (hk : deg E V k r=16) : False := by
  obtain ⟨F,b⟩ := normalize g p zv jp rz hz hr ip kp ji jk ik hi hk
  exact conclude b complete

theorem cannot61 {E : Edges} {V P : List Nat} (g : Good E V P)
    (p : P.length=4) (n : V.length=61) : False := by
  obtain ⟨z,zv,j,jp,r,rz,hz,hr,i,ip,k,kp,ji,jk,ik,hi,hk⟩ :=
    Ripple.necessary61 g p n
  exact noTriple g p zv jp rz hz (Nat.le_of_eq hr.symm) ip kp ji jk ik hi hk

end Schur.Crest

namespace Schur

theorem atMost {n k : Nat}
    (stop : ∀ {E : Edges} {V P : List Nat}, Good E V P → P.length=k → V.length=n+1 → False) :
    Bound k n := by
  intro E V P g p
  apply Nat.le_of_not_gt
  intro lt
  let S := V.take (n+1)
  have sub : ∀ a ∈ S, a ∈ V := fun _ h => List.mem_of_mem_take h
  have s : Good E S P :=
    ⟨g.vertices.sublist (List.take_sublist _ _),g.colors,
    fun x hx y hy => g.symm x (sub x hx) y (sub y hy),
    fun x hx y hy => g.uses x (sub x hx) y (sub y hy),
    fun x hx y hy z hz => g.triangle x (sub x hx) y (sub y hy) z (sub z hz)⟩
  exact stop s p (by simp only [S,List.length_take]; omega)

theorem four60 : Bound 4 60 := atMost Crest.cannot61

theorem upper61 (c : Fin 61 → Fin 61 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d :=
  toFiniteRamsey four60 c

theorem sixAfter61 : Bound 6 1806 :=
  stepParity (step four60) (by decide) (by decide)

theorem schurFrom61 {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) :
    N ≤ 12642 := by
  have h : Bound 7 12643 := step sixAfter61
  have a := h (toGraph ok) (by simp)
  rw [List.length_range] at a
  omega

end Schur
