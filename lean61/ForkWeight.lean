import ThinFork

/-! Weight of the 16 by 14 rectangle. If both sides together contain
at most seven low vertices in colour j, a row at a high vertex has
weight at least four, or a row at a low vertex has weight at least five. -/
namespace Schur.F59
open Dense Reach Charge DoubleHit
variable {G : F59} {i j r : Nat}

def lowTag (G : F59) (j v : Nat) : Nat := if G.Meets v j then 0 else 1

theorem countLow (G : F59) (rv : r ∈ G.V) (i j : Nat) :
    total (G.N r i) (G.lowTag j) = deg G.E (G.lowSet j) i r := by
  rw [weighted G.good rv]
  unfold deg lowSet
  rw [filteredTotal]
  apply total_eq
  intro x _
  unfold lowTag
  by_cases h : G.Meets x j <;> simp [h]

def StrongRow (G : F59) (i j r : Nat) : Prop :=
  ∃ x ∈ G.N r i, 4 + G.lowTag j x ≤ deg G.E (G.N r j) j x

theorem Sides.weight (t : G.Sides i j) (rv : r ∈ G.V) (s : G.Solo r i) :
    56 ≤ total (G.N r i) (deg G.E (G.N r j) j) + deg G.E (G.lowSet j) j r := by
  have h : total (G.N r j) (fun _ => 4) ≤ total (G.N r j)
      (fun y => deg G.E (G.N r i) j y + G.lowTag j y) := by
    apply total_le
    intro y hy
    have yv := ((nbr_mem G.good).mp hy).1
    have a := starLower G.good G.p yv t.jp t.ip t.ij (G.rev rv hy)
    have b := interchange G.good rv yv i j
    have mn : 14 ≤ G.d y j := by
      rcases t.either y yv with h|h|h
      · exact Nat.le_of_eq (h.2 j t.jp (Ne.symm t.ij)).symm
      · rw [h.1]; decide
      exact Nat.le_trans (by decide : 14 ≤ 15) h.2
    change G.d y j ≤ deg G.E (nbr G.E G.V y j) i r + 11 at a
    rw [b]
    unfold lowTag
    by_cases h : G.Meets y j
    · rw [ite_eq_left h]
      have : 15 ≤ G.d y j := h
      omega
    rw [ite_eq_right h]
    omega
  have size : (G.N r j).length = 14 :=
    (degree_list G.good j r rv).symm.trans (s.2 j t.jp (Ne.symm t.ij))
  rw [total_const,size,total_add,countLow G rv,cross_sum G.good
    (fun _ a => ((nbr_mem G.good).mp a).1) (fun _ a => ((nbr_mem G.good).mp a).1)] at h
  exact h

theorem Sides.someFour (t : G.Sides i j) (rv : r ∈ G.V) (s : G.Solo r i)
    (choice : FourOrTwo G.E (G.lowSet j) i j r) :
    ∃ x ∈ G.N r i, 4 ≤ deg G.E (G.N r j) j x := by
  have b := t.weight rv s
  have cap : deg G.E (G.lowSet j) j r ≤ 5 := by
    unfold FourOrTwo at choice
    omega
  have n : (G.N r i).length = 16 := (degree_list G.good i r rv).symm.trans s.1
  apply Classical.byContradiction
  intro no
  have h : total (G.N r i) (deg G.E (G.N r j) j) ≤ total (G.N r i) (fun _ => 3) := by
    apply total_le
    intro x hx
    exact Nat.le_of_not_gt fun a => no ⟨x,hx,a⟩
  rw [total_const,n] at h
  omega

theorem Sides.sevenRow (t : G.Sides i j) (rv : r ∈ G.V) (s : G.Solo r i)
    (seven : deg G.E (G.lowSet j) i r + deg G.E (G.lowSet j) j r ≤ 7) :
    G.StrongRow i j r := by
  have b := t.weight rv s
  have n : (G.N r i).length = 16 := (degree_list G.good i r rv).symm.trans s.1
  apply Classical.byContradiction
  intro no
  have h : total (G.N r i) (deg G.E (G.N r j) j) ≤ total (G.N r i)
      (fun x => 3 + G.lowTag j x) := by
    apply total_le
    intro x hx
    have w : ¬4 + G.lowTag j x ≤ deg G.E (G.N r j) j x := fun a => no ⟨x,hx,a⟩
    omega
  rw [total_add,total_const,n,countLow G rv] at h
  omega
end Schur.F59
