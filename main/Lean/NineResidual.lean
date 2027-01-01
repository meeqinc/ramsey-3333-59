import ResidualInput
import LedgerFinal

/-! What remains before the 4+5 test.  If a colour occurs at degree
16 anywhere, a low vertex in that colour must be balanced.  Every
full source in such a colour reaches each low, non-solo receiver by
a length-two path whose middle vertex witnesses the final test. -/
namespace Schur.F59.CrossFloor
variable {G : F59} {c u s r : Nat}

structure Nine (G : F59) extends EightChecks G where
  noSolo : ¬G.CrossAt 16 G.One

theorem Nine.full (e : Nine G) : G.NeighboursHigh :=
  G.fullOfOnly e.noMark e.noSolo

theorem Nine.locate (e : Nine G) (uv : u ∈ G.V) (cp : c ∈ G.P)
    (ud : G.d u c = 16) (rv : r ∈ G.V) (rl : G.d r c ≤ 14) :
    G.d r c = 14 ∧ Level G r ∧
    ∃ s ∈ G.N u c, r ∈ G.N s c ∧ G.d s c = 15 ∧ (G.One r ∨ ShortAt G s r c) := by
  have miss : r ∉ G.N u c := by
    intro h
    have := e.full u uv c cp ud r h
    unfold Meets at this
    omega
  obtain ⟨s,sn,sr⟩ := saturation G.good G.p uv cp rv ud miss
  have sv := ((nbr_mem G.good).mp sn).1
  have rn : r ∈ G.N s c := (nbr_mem G.good).mpr ⟨rv,fun h => miss (h.symm ▸ sn),sr⟩
  have sh := e.full u uv c cp ud s sn
  have eq : G.d s c = 15 := by
    have cap := G.cap sv cp
    have not16 : G.d s c ≠ 16 := by
      intro h
      have := e.full s sv c cp h r rn
      unfold Meets at this
      omega
    unfold Meets at sh
    omega
  obtain ⟨a,b⟩ := inflow e.toLaws sv cp sh rn rl
  exact ⟨a,b,s,sn,rn,eq,atLow e.toLaws sv cp sh rn rl⟩

theorem Nine.uneven (e : Nine G) (rv : r ∈ G.V) (low : ¬ Level G r)
    (cp : c ∈ G.P) (a : G.Active c) : G.Meets r c := by
  obtain ⟨u,uv,ud⟩ := a
  apply Classical.byContradiction
  intro h
  exact low (e.locate uv cp ud rv (by unfold Meets at h; omega)).2.1

theorem Nine.toShort (e : Nine G) (uv : u ∈ G.V) (cp : c ∈ G.P)
    (ud : G.d u c = 16) (rv : r ∈ G.V) (rl : G.d r c ≤ 14) (multi : ¬G.One r) :
    ∃ s ∈ G.N u c, r ∈ G.N s c ∧ ShortAt G s r c := by
  obtain ⟨_,_,s,sn,rn,_,d⟩ := e.locate uv cp ud rv rl
  exact ⟨s,sn,rn,d.resolve_left multi⟩

theorem Nine.force (e : Nine G) :
    ∃ s ∈ G.V, ∃ c ∈ G.P, ∃ r ∈ G.N s c, ShortAt G s r c := by
  obtain ⟨s,sv,c,cp,h,r,rn,v⟩ := (afterFull e.toEightChecks e.noSolo).2
  exact ⟨s,sv,c,cp,r,rn,h,v⟩

end Schur.F59.CrossFloor

namespace Schur.Join.Source.Ledger
open Board Rect Finish F59.CrossFloor

def beforeFour : List Key := marked 16 ++ solo ++ marked 15 ++ five

theorem afterNine (m15 : Half.Check 15) (m16 : Half.Check 16)
    (sat : Covered beforeFour) (a : EndTest endOne) (b : EndTest endTwo)
    (d : WeightTest) (G : F59) : Nine G := by
  refine ⟨eightInputs m15 m16 (markedChecked ?_) (markedChecked ?_) (fiveChecked ?_) a b d G,
    Contact.forbidden (contacts (soloCases (soloProof (soloChecked ?_)))) G⟩
  all_goals
    apply sat.restrict
    intro k hk
    simp [beforeFour,hk]

theorem finishSeparate (m15 : Half.Check 15) (m16 : Half.Check 16)
    {first last : List Item} (sat : verify first beforeFour = true)
    (a : EndTest endOne) (b : EndTest endTwo) (d : WeightTest)
    (more : verify last four = true) : Bound 4 58 := by
  apply boundFrom59
  intro G
  have e := afterNine m15 m16 (sound sat) a b d G
  exact Orbit.fourRows (fours (fourCases (fourProof (fourChecked (sound more))))) G
    (afterFull e.toEightChecks e.noSolo).2

end Schur.Join.Source.Ledger
