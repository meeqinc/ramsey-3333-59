import TenPatterns
import WindowChecks

/-! A second composition through local consequences on the same
counterexample. This also separates the three-test floor and the
eight-test obstruction from the two remaining finite checks. -/
namespace Schur
open Join Board Source Rect Finish F59.CrossFloor

theorem lawsFromThree (nm : CheckedMarked 16) (x : CheckedMarked 15)
    (five : CheckedFive) (G : F59) : Laws G :=
  ⟨Marked.first (cuts (markCases (markProof nm))),
   Marked.second (cuts (markCases (markProof x))) G,
   Orbit.fiveRows (fives (fiveCases (fiveProof five))) G⟩

theorem eightInputs (m15 : Half.Check 15) (m16 : Half.Check 16)
    (nm : CheckedMarked 16) (x : CheckedMarked 15) (five : CheckedFive)
    (one : EndTest endOne) (two : EndTest endTwo) (weight : WeightTest)
    (G : F59) : EightChecks G :=
  ⟨lawsFromThree nm x five G,
   Mixed.mixed (by decide) (Rect.mixed (Half.reps (Half.necessity m15))),
   Mixed.mixed (by decide) (Rect.mixed (Half.reps (Half.necessity m16))),
   Twin.wideGone (Rect.wide (Reorder.holes Reorder.one Reorder.fromOne (byOne one))) G,
   Twin.twoGone (Rect.short (Reorder.holes Reorder.two Reorder.fromTwo (byTwo two))) G,
   Twin.forkGone (Rect.weighted (Reorder.split (byWeight weight))) G⟩

theorem afterEight (m15 : Half.Check 15) (m16 : Half.Check 16)
    (nm : CheckedMarked 16) (x : CheckedMarked 15) (five : CheckedFive)
    (one : EndTest endOne) (two : EndTest endTwo) (weight : WeightTest)
    (G : F59) :
    ∃ s ∈ G.V, ∃ c ∈ G.P, ∃ r ∈ G.N s c, G.d r c = 14 ∧ Level G r ∧
      ((G.d s c = 16 ∧ G.One r) ∨ ShortAt G s r c) :=
  forcedEdge (eightInputs m15 m16 nm x five one two weight G)

theorem fromLocalChecks (m15 : Half.Check 15) (m16 : Half.Check 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (one : EndTest endOne) (two : EndTest endTwo) (weight : WeightTest) :
    Bound 4 58 := by
  have bad (G : F59) : False := by
    rcases residual (eightInputs m15 m16 nm x five one two weight G) with a|a
    · exact Contact.forbidden (contacts (soloCases (soloProof p))) G a
    exact Orbit.fourRows (fours (fourCases (fourProof four))) G a
  intro E L C g hp
  exact boundFrom59 bad g hp

end Schur
