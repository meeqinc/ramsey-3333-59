import MarkedFinal
import LayerPairs

/-! All eleven local inputs are indexed by finite lists of named
configurations. Their exclusions are explicit hypotheses. There is no
import of a solver result, a theorem of a preprint, or a new axiom. -/
namespace Schur
open Join

theorem fromElevenLists
    (m15 : Mixed.Excluded 15) (m16 : Mixed.Excluded 16)
    (nm : Marked.Excluded 16) (p : Contact.Absent) (x : Marked.Excluded 15)
    (five : Orbit.Excluded 5) (four : Orbit.Excluded 4)
    (one : Twin.Exclude Twin.Wide) (two : Twin.Exclude Twin.Exact)
    (large : Layer.ExcludeTests) (weighted : Twin.Exclude Twin.Weighted) : Bound 4 58 :=
  fromFiveLists (Mixed.mixed (by decide) m15) (Mixed.mixed (by decide) m16)
    nm p x five four (Twin.wideGone one) (Twin.twoGone two) (Layer.finite.2 large)
    (Twin.forkGone weighted)

theorem schurFromElevenLists
    (m15 : Mixed.Excluded 15) (m16 : Mixed.Excluded 16)
    (nm : Marked.Excluded 16) (p : Contact.Absent) (x : Marked.Excluded 15)
    (five : Orbit.Excluded 5) (four : Orbit.Excluded 4)
    (one : Twin.Exclude Twin.Wide) (two : Twin.Exclude Twin.Exact)
    (large : Layer.ExcludeTests) (weighted : Twin.Exclude Twin.Weighted)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromElevenLists m15 m16 nm p x five four one two large weighted) ok

end Schur
