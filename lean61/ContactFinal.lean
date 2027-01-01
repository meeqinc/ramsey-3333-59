import ContactSelect
import ContactPass
import ContactCount

/-! The only input about the solo receiver is exclusion of each of
the listed placements. The separate computation of those exclusions
is not part of the coverage proof. -/
namespace Schur.Join.Contact

theorem covers {G : F59} (h : G.CrossAt 16 G.One) :
    ∃ s c r i j k e y a, (e,y,a) ∈ placements ∧ Situated G s c r i j k e y (word y a) :=
  every (fun _ hy => checkedY hy) h

theorem forbidden (excluded : Absent) (G : F59) : ¬G.CrossAt 16 G.One := by
  intro h
  obtain ⟨s,c,r,i,j,k,e,y,a,z,p⟩ := covers h
  exact excluded e y a z G s c r i j k p

theorem finite : placements.length = 115905 ∧ (Absent → ∀ G : F59, ¬G.CrossAt 16 G.One) :=
  ⟨total,forbidden⟩

end Schur.Join.Contact
namespace Schur
open Join.Orbit

theorem fromContacts
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : Join.Contact.Absent)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : Excluded 5) (four : Excluded 4)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) :
    Bound 4 58 :=
  fromOrbitLists m15 m16 nm (Join.Contact.forbidden p) x five four one two large weighted

theorem schurFromContacts
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : NoMark 59 16) (p : Join.Contact.Absent)
    (x : ∀ G : F59, ¬G.CrossAt 15 G.Rich)
    (five : Excluded 5) (four : Excluded 4)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromContacts m15 m16 nm p x five four one two large weighted) ok
end Schur
