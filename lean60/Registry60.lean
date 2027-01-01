import LaceFinal

/-!
The two bounds in the form used by the registry Leaps in Bounds
(`LeapsInBounds.MulticolorRamsey.UpperBound 4 60` and `LeapsInBounds.Schur.UpperBound 7 12433`),
written out with core Lean only.
-/
namespace Schur

/-- `R(3,3,3,3) ≤ 60`. -/
theorem registryRamsey : ∀ c : Fin 60 → Fin 60 → Fin 4,
    ∃ a b d : Fin 60, a < b ∧ b < d ∧ c a b = c a d ∧ c a b = c b d :=
  upper60

theorem sumOfValidBound
    (h : ∀ {c : Nat → Nat} {N : Nat}, Valid c 7 N → N ≤ 12433) :
    ∀ c : Nat → Fin 7, ∃ x y : Nat,
      0 < x ∧ 0 < y ∧ x + y ≤ 12433 + 1 ∧ c x = c y ∧ c (x + y) = c x := by
  intro c
  apply Classical.byContradiction
  intro no
  have v : Valid (fun n => (c n).val) 7 (12433 + 1) :=
    ⟨fun d _ _ => (c d).isLt, fun a b ha hb hab e1 e2 =>
      no ⟨a, b, ha, hb, hab, Fin.ext e1, Fin.ext e2⟩⟩
  have := h v
  omega

/-- `S(7) ≤ 12433`: every colouring of `1, …, 12434` with seven colours has a
monochromatic solution of `x + y = z`. -/
theorem registrySchur : ∀ c : Nat → Fin 7, ∃ x y : Nat,
    0 < x ∧ 0 < y ∧ x + y ≤ 12433 + 1 ∧ c x = c y ∧ c (x + y) = c x :=
  sumOfValidBound schurFrom60

end Schur

#print axioms Schur.registryRamsey
#print axioms Schur.registrySchur
