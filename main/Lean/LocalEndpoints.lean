import DeleteChecks

/-! Endpoints stated only in terms of the local graph conditions.
No clause representation, decoder, choice of representatives, or
solver occurs in the statements of these implications. -/
namespace Schur

theorem pure60 (m : MixedSideForbidden 16)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (f : ∀ G : F59, ¬G.FiveFlat) :
    Bound 4 59 :=
  byDeletion (fun H => H.replyOfTwo (x H) (f H)) m

theorem upperOfThreeLocal (m : MixedSideForbidden 16)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (f : ∀ G : F59, ¬G.FiveFlat)
    (χ : Fin 60 → Fin 60 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ χ a b = χ a d ∧ χ a b = χ b d :=
  toFiniteRamsey (pure60 m x f) χ

theorem schurOfThreeLocal (m : MixedSideForbidden 16)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (f : ∀ G : F59, ¬G.FiveFlat)
    {w : Nat → Nat} {N : Nat} (ok : Valid w 7 N) : N ≤ 12433 :=
  conditionalBase (pure60 m x f) ok

theorem upperOfTenLocal (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (P : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (X : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (weight : ∀ G : F59, ¬G.WeightedFork) (χ : Fin 59 → Fin 59 → Fin 4) :
    ∃ a b d, a < b ∧ b < d ∧ χ a b = χ a d ∧ χ a b = χ b d :=
  toFiniteRamsey (fromTenLocal m15 m16 nm P X five four one two weight) χ

theorem schurOfTenLocal (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (P : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (X : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (weight : ∀ G : F59, ¬G.WeightedFork)
    {w : Nat → Nat} {N : Nat} (ok : Valid w 7 N) : N ≤ 12222 :=
  schurAfter59 (fromTenLocal m15 m16 nm P X five four one two weight) ok

end Schur
