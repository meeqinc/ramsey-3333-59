import AfterFiftyNine

/-! The implication in the usual finite formulation. Only the proposed
Ramsey bound is assumed. Colours on the diagonal and the lower half of
the matrix play no role. -/
namespace Schur

theorem fromFiniteRamsey {M k : Nat} (pos : 0 < k)
    (h : ∀ c : Fin (M+1) → Fin (M+1) → Fin k,
      ∃ a b d, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d) :
    Bound k M := by
  intro E X P g hk
  apply Classical.byContradiction
  intro small
  have size : M + 1 ≤ X.length := by omega
  let pt (i : Fin (M+1)) := X[i.val]'(Nat.lt_of_lt_of_le i.isLt size)
  have xv (i) : pt i ∈ X := List.getElem_mem _
  have diff {i j : Fin (M+1)} (lt : i < j) : pt i ≠ pt j := by
    intro eq
    have same : i.val = j.val := g.vertices.getElem_inj.mp eq
    exact Nat.ne_of_lt lt same
  let rank (v : Nat) : Fin k :=
    if hv : v ∈ P then ⟨P.idxOf v,by rw [←hk];exact List.idxOf_lt_length_iff.mpr hv⟩
    else ⟨0,pos⟩
  have restore {v : Nat} (hv : v ∈ P) :
      P[(rank v).val]'(by rw [hk];exact (rank v).isLt) = v := by
    dsimp [rank]
    split
    · exact List.getElem_idxOf _
    · contradiction
  have inj {u v : Nat} (hu : u ∈ P) (hv : v ∈ P) (eq : rank u = rank v) :
      u = v :=
    (restore hu).symm.trans ((getElem_congr rfl (congrArg Fin.val eq) _).trans (restore hv))
  obtain ⟨a,b,d,ab,bd,e,f⟩ := h (fun i j => rank (E (pt i) (pt j)))
  have ad : a < d := Nat.lt_trans ab bd
  have mem {i j : Fin (M+1)} (u : i < j) := g.uses _ (xv i) _ (xv j) (diff u)
  exact g.triangle _ (xv a) _ (xv b) _ (xv d) (diff ab) (diff ad) (diff bd)
    (inj (mem ab) (mem ad) e) (inj (mem ab) (mem bd) f).symm

theorem schur7_of_ramsey59
    (ramsey : ∀ c : Fin 59 → Fin 59 → Fin 4,
      ∃ a b d, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d) :
    ∀ χ : Nat → Fin 7, ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a+b ≤ 12223 ∧
      χ a = χ b ∧ χ (a+b) = χ a := by
  intro χ
  apply Classical.byContradiction
  intro contra
  have good : Valid (fun i => (χ i).val) 7 12223 := by
    refine ⟨fun i _ _ => (χ i).isLt, ?_⟩
    intro a b ha hb hab e f
    exact contra ⟨a,b,ha,hb,hab,Fin.ext e,Fin.ext f⟩
  have small := schurAfter59 (fromFiniteRamsey (M:=58) (by decide) ramsey) good
  omega

end Schur
