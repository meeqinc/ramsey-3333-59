import ForkMarks

namespace Schur.F59
variable (G : F59)

/-- In the two-way case the 11 and 9 witnesses use the very same
two colours as the global palette of high colours. -/
def ClearFork : Prop := ∃ c ∈ G.P, ∃ i ∈ G.P, c ≠ i ∧
    (∀ z ∈ G.V, G.Solo z c ∨ G.Solo z i ∨ (G.Meets z c ∧ G.Meets z i)) ∧
    (∀ z ∈ G.V, ∀ k ∈ G.P, G.Meets z k → k=c ∨ k=i) ∧
    ∃ r ∈ G.V, G.Solo r c ∧
      (∀ x ∈ G.N r c, G.Meets x c ∧ ¬MarkAt G.E G.V G.P x c) ∧
      (∀ y ∈ G.N r i, G.Meets y c ∧ (G.Solo y c ∨ G.d y i = 15)) ∧
      11 ≤ deg G.E (G.richSet i) c r ∧ 9 ≤ deg G.E (G.richSet i) i r

theorem clearFork (side : OneSideForbidden) (nm : NoMark 59 16)
    (full : G.NeighboursHigh) (buf : G.Buffered) (f : G.DenseFork) : G.ClearFork := by
  obtain ⟨c,cp,i,ip,ci,split,t⟩ := f
  have sides : G.Sides c i := ⟨cp,ip,ci,split,nm,full,buf⟩
  exact ⟨c,cp,i,ip,ci,split,fun _ h _ kp => sides.twoOnly side h kp,t⟩

theorem clearAlternatives (side : OneSideForbidden) (nm : NoMark 59 16)
    (full : G.NeighboursHigh) (buf : G.Buffered) (grid : ¬G.LocalRows) :
    G.ClearCommon ∨ G.ClearFork :=
  (G.denseOrCommon side nm full buf grid).imp_right (G.clearFork side nm full buf)
end Schur.F59

namespace Schur
theorem fromClear (side : OneSideForbidden) (nm : NoMark 59 16)
    (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich) (b : ∀ G : F59, ¬G.CrossAt 15 G.Flat)
    (grid : ∀ G : F59, ¬G.LocalRows)
    (common : ∀ G : F59, G.NeighboursHigh → G.Buffered → ¬G.LocalRows → ¬G.ClearCommon)
    (fork : ∀ G : F59, G.NeighboursHigh → G.Buffered → ¬G.ClearFork) : Bound 4 58 :=
  fromDense side nm p x b grid
    (fun G a u => common G a u (grid G))
    (fun G a u h => fork G a u (G.clearFork side nm a u h))
end Schur
