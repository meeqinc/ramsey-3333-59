import AfterFiftyNine

/-! MixedSideForbidden already allows all 15 selected rows to be
high in both colours. There is no need to assume OneSideForbidden
as an independent finite assertion. -/
namespace Schur

theorem mixedImpliesSide (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16) :
    OneSideForbidden := by
  intro E V P g hp r rv c cp i ip ne a b rows cols
  have cap := deg_le16 g hp ip rv
  have use : MixedSideForbidden (deg E V i r) := by
    rcases (show deg E V i r = 15 ∨ deg E V i r = 16 by omega) with eq|eq
    · exact eq.symm ▸ m15
    · exact eq.symm ▸ m16
  let X := nbr E V r c
  have nd : X.Nodup := List.filter_sublist.nodup (g.vertices.erase r)
  have size : 15 ≤ X.length := Nat.le_trans a (Nat.le_of_eq (degree_list g c r rv))
  have sub := List.take_sublist 15 X
  exact use g hp r rv c cp i ip ne a rfl (X.take 15) (sub.nodup nd) sub.subset
    (by rw [List.length_take,Nat.min_eq_left size])
    (fun x hx => Or.inl (rows x (sub.subset hx))) cols

theorem fromMixedOnly (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.TwoGaps)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) :
    Bound 4 58 :=
  fromWideOne (mixedImpliesSide m15 m16) m15 m16 nm p x five four one two large weighted

theorem schurFromMixedOnly (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : ∀ G : F59, ¬G.CrossAt 16 G.One)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : ∀ G : F59, ¬G.FiveFlat) (four : ∀ G : F59, ¬G.FourFlat)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.TwoGaps)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromMixedOnly m15 m16 nm p x five four one two large weighted) ok
end Schur
