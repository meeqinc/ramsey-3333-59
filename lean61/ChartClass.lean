import SixteenPlace
import SixteenCases

/-! A catalogue theorem with all hypotheses discharged up to the original
triangle condition and the sizes. The root of a K16 may be prescribed.
The K15 convention deletes the last position of the same two charts. -/
namespace Schur.Sixteen
variable {E : Edges} {V P : List Nat} {k h r t : Nat}

theorem chart16 (g : Good E V P) (p : P.length = 3) (len : V.length = 16)
    (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h) (rv : r ∈ V) :
    ∃ t f, (t=U ∨ t=T) ∧ Placed E V k h t 16 f ∧ f 0 = r :=
  place16 classify g p len kp hp kh rv

theorem chart15 (g : Good E V P) (p : P.length = 3) (len : V.length = 15)
    (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h) :
    ∃ t f, (t=U ∨ t=T) ∧ Placed E V k h t 15 f :=
  place15 classify g p len kp hp kh

theorem highChart (g : Good E V P) (p : P.length = 3) (len : 15 ≤ V.length)
    (kp : k ∈ P) (hp : h ∈ P) (kh : k ≠ h) :
    ∃ t f, (t=U ∨ t=T) ∧ Placed E V k h t V.length f := by
  have b := three g p
  by_cases n : V.length = 15
  · rw [n];exact chart15 g p n kp hp kh
  obtain ⟨x,xv⟩ := List.length_pos_iff_exists_mem.mp (show 0 < V.length by omega)
  have m : V.length = 16 := by omega
  obtain ⟨t,f,z,s,_⟩ := chart16 g p m kp hp kh xv
  rw [m];exact ⟨t,f,z,s⟩

theorem atNeighbour (g : Good E V P) (p : P.length = 4) (rv : r ∈ V)
    {i : Nat} (ip : i ∈ P) (d : 15 ≤ deg E V i r)
    (kp : k ∈ P.erase i) (hp : h ∈ P.erase i) (kh : k ≠ h) :
    ∃ t f, (t=U ∨ t=T) ∧ Placed E (nbr E V r i) k h t (deg E V i r) f := by
  rw [degree_list g i r rv] at d ⊢
  exact highChart (g.neighbors rv i) (by rw [List.length_erase_of_mem ip,p]) d kp hp kh
end Schur.Sixteen
