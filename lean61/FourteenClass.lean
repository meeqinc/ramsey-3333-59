import FourteenRoot
import FourteenMatches
import FourteenPlace
import ChartClass

/-! The three-colour catalogues for neighbourhoods of sizes 14, 15, 16. -/
namespace Schur.Fourteen
open Sixteen
variable {E : Edges} {L R : List Nat} {k h r i : Nat}

theorem classify (v : Valid E) : NamedFits E := rename names v (doneRoot E v (empty E))

theorem chart14 (g : Good E L R) (p : R.length = 3) (size : L.length = 14)
    (kp : k ∈ R) (hp : h ∈ R) (kh : k ≠ h) :
    ∃ j f, j < 651 ∧ Placed E L k h (named j) 14 f :=
  place14 doneRoot names g p size kp hp kh

theorem atFourteen (g : Good E L R) (p : R.length = 4) (rv : r ∈ L)
    (ip : i ∈ R) (size : deg E L i r = 14)
    (kp : k ∈ R.erase i) (hp : h ∈ R.erase i) (kh : k ≠ h) :
    ∃ j f, j < 651 ∧ Placed E (nbr E L r i) k h (named j) 14 f := by
  rw [degree_list g i r rv] at size
  exact chart14 (g.neighbors rv i) (by rw [List.length_erase_of_mem ip,p]) size kp hp kh

def Listed (n t : Nat) : Prop :=
  (n = 14 ∧ ∃ j, j < 651 ∧ t = named j) ∨
  ((n = 15 ∨ n = 16) ∧ (t = U ∨ t = T))

theorem fromFourteen (g : Good E L R) (p : R.length = 4) (rv : r ∈ L) (ip : i ∈ R)
    (low : 14 ≤ deg E L i r) (kp : k ∈ R.erase i) (hp : h ∈ R.erase i) (kh : k ≠ h) :
    ∃ t f, Listed (deg E L i r) t ∧ Placed E (nbr E L r i) k h t (deg E L i r) f := by
  by_cases m : deg E L i r = 14
  · obtain ⟨j,f,hj,u⟩ := atFourteen g p rv ip m kp hp kh
    rw [m]
    exact ⟨_,f,.inl ⟨rfl,j,hj,rfl⟩,u⟩
  have top : deg E L i r ≤ 16 := by
    rw [degree_list g i r rv]
    exact three (g.neighbors rv i) (by rw [List.length_erase_of_mem ip,p])
  obtain ⟨t,f,q,b⟩ := atNeighbour g p rv ip (by omega) kp hp kh
  exact ⟨t,f,.inr ⟨by omega,q⟩,b⟩
end Schur.Fourteen
