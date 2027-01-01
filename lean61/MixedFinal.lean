import MixedDegree

/-! Ordered rectangle tests at five sizes or types. These are
sufficient inputs, not assertions that external jobs have finished. -/
namespace Schur
open Join Source Rect Reorder

theorem fromTenSearches
    (m15 : Half.Reps 15) (m16 : Half.Reps 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (a : ByHoles One) (b : ByHoles Two) (d : ByWeights) : Bound 4 58 :=
  fromTenOrderedInputs (Half.reps m15) (Half.reps m16) nm p x five four a b d

theorem schurFromTenSearches
    (m15 : Half.Reps 15) (m16 : Half.Reps 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (a : ByHoles One) (b : ByHoles Two) (d : ByWeights)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromTenSearches m15 m16 nm p x five four a b d) ok

end Schur
