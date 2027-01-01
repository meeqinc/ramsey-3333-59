import ClanEnds
import SourceFinal

/-! Ten independent inputs suffice. The 13-mark problem in the older
eleven-input statement is derived from the weighted 16 by 14 test. -/
namespace Schur.F59
open Join.Layer
variable {G : F59}

theorem HeavyFork.weighted (q : G.HeavyFork) : G.WeightedFork := by
  obtain ⟨i,j,t,k,kp,ik,jk,ca,cb,r,rv,ri,rj,h⟩ := q
  have p : Base G i j k r := ⟨t,kp,ik,jk,ca,cb,rv,ri,rj⟩
  have pos : 0 < (G.lowSet i).length ∧ 0 < (G.lowSet j).length := by
    have := p.limitsAt.1.1
    have := p.limitsAt.2.1
    have := p.swap.limitsAt.1.1
    have := p.swap.limitsAt.2.1
    have := degCard (G:=G) (v:=r) (i:=i) (G.lowSet i)
    have := degCard (G:=G) (v:=r) (i:=j) (G.lowSet i)
    have := degCard (G:=G) (v:=r) (i:=i) (G.lowSet j)
    have := degCard (G:=G) (v:=r) (i:=j) (G.lowSet j)
    unfold loadBoth incidence at h
    omega
  by_cases big : 11 ≤ (G.lowSet j).length ∧ 11 ≤ (G.lowSet i).length
  · apply Classical.byContradiction
    intro w
    obtain ⟨l,b⟩ := t.doubleClass kp ik jk ca cb w
    exact b.impossible big.1 big.2 ⟨r,rv,ri,rj,h⟩
  rcases Nat.le_total (G.lowSet j).length (G.lowSet i).length with v|v
  · obtain ⟨x,hx,a,b⟩ := t.strongCentre pos.2 (by omega) v
    exact t.withCentre hx a b
  obtain ⟨x,hx,a,b⟩ := t.swap.strongCentre pos.1 (by omega) v
  exact t.swap.withCentre hx a b

end Schur.F59

namespace Schur
open Join Board Source Rect

theorem fromTenLists
    (m15 : Mixed.Excluded 15) (m16 : Mixed.Excluded 16)
    (nm : Marked.Excluded 16) (p : Contact.Absent) (x : Marked.Excluded 15)
    (five : Orbit.Excluded 5) (four : Orbit.Excluded 4)
    (one : Twin.Exclude Twin.Wide) (two : Twin.Exclude Twin.Exact)
    (weighted : Twin.Exclude Twin.Weighted) : Bound 4 58 :=
  fromFiveLists (Mixed.mixed (by decide) m15) (Mixed.mixed (by decide) m16)
    nm p x five four (Twin.wideGone one) (Twin.twoGone two)
    (fun G h => Twin.forkGone weighted G h.weighted) (Twin.forkGone weighted)

theorem fromTenInputs
    (m15 : MixedTest 15) (m16 : MixedTest 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (one : Tests Fifteen) (two : Tests FourteenRows)
    (weighted : Tests Weights) : Bound 4 58 :=
  fromTenLists (Rect.mixed m15) (Rect.mixed m16) (cuts (markCases (markProof nm)))
    (contacts (soloCases (soloProof p))) (cuts (markCases (markProof x)))
    (fives (fiveCases (fiveProof five))) (fours (fourCases (fourProof four)))
    (Rect.wide one) (Rect.short two) (Rect.weighted weighted)

theorem schurFromTenInputs
    (m15 : MixedTest 15) (m16 : MixedTest 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (one : Tests Fifteen) (two : Tests FourteenRows)
    (weighted : Tests Weights)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromTenInputs m15 m16 nm p x five four one two weighted) ok

end Schur
