import JoinFollow
import JoinTally

/-! The representative lists are finite kernel-checked lists. The two
remaining obligations on these lists concern extending the indicated
graphs to 59 vertices, not completeness of the lists. -/
namespace Schur.Join.Orbit
variable {b : Nat}

theorem allTiles (bb : b=4 ∨ b=5) : ∀ e ∈ kept b, tile e := by
  rcases bb with rfl|rfl
  · exact verified4
  exact verified5

def Excluded (b : Nat) : Prop :=
  ∀ e a d, (e,a,d) ∈ finalCases b →
  ∀ G : F59, ∀ s c r i j k, G.d r c ≤ 14 →
    (b = 4 → G.d r c = 14 ∧ G.d r k = 14) →
    ¬Pair G s c r i j k (decode e) a d

theorem sufficesForAll (bb : b=4 ∨ b=5) (test : Excluded b) : Absent b (AllFlat b) := by
  intro G s c r i j k m u v h low more occ
  obtain ⟨e,he,a,d,p|p⟩ := reachPair bb h.1 occ
  · obtain ⟨l,q,hq,u|u⟩ := selectedAt bb he (allTiles bb e he) p
    · exact test e l q hq G s c r i j k low more u
    exact test e l q hq G s c r j i k low more u
  obtain ⟨l,q,hq,u|u⟩ := selectedAt bb he (allTiles bb e he) p
  · exact test e l q hq G s c r j i k low more u
  exact test e l q hq G s c r i j k low more u

theorem fiveRows (test : Excluded 5) (G : F59) : ¬G.FiveFlat :=
  Join.five (allFlatCovers 5) (sufficesForAll (.inr rfl) test)

theorem fourRows (test : Excluded 4) (G : F59) : ¬G.FourFlat :=
  Join.four (allFlatCovers 4) (sufficesForAll (.inl rfl) test)

theorem finiteLists :
    ((finalCases 5).length = 6558 ∧ (Excluded 5 → ∀ G : F59, ¬G.FiveFlat)) ∧
    ((finalCases 4).length = 16680 ∧ (Excluded 4 → ∀ G : F59, ¬G.FourFlat)) :=
  ⟨⟨count5,fiveRows⟩,⟨count4,fourRows⟩⟩
end Schur.Join.Orbit

namespace Schur
open Join.Orbit

theorem fromOrbitLists
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : Excluded 5) (four : Excluded 4)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) :
    Bound 4 58 :=
  fromExactTwo m15 m16 nm p x (fiveRows five) (fourRows four) one two large weighted
end Schur
