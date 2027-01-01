import MarkedProof
import MarkedChecks
import ContactFinal

/-! The two marked hypotheses can be put on lists of actual
placements. A 16-sender may face any degree of the receiving colour.
A 15-sender need only face a receiver of degree at most fourteen. -/
namespace Schur.Join.Marked
variable {G : F59} {n : Nat}

def Excluded (n : Nat) : Prop :=
  ∀ h, belongs n h → ∀ G : F59, ∀ s c r i j k,
    (n=15 → G.d r c ≤ 14) → ¬At G s c r i j k h

theorem coverage (h : Source G n) :
    ∃ s c r i j k z, belongs n z ∧ (n=15 → G.d r c ≤ 14) ∧ At G s c r i j k z := by
  obtain ⟨s,c,r,i,j,k,m,f,g,w,fam,p,low⟩ := start h
  obtain ⟨a,b,mv⟩ := reduceArms fam p
  have inside := included fam p
  have all : tile m := by
    rcases fam.2.2.2 with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact verified16 m inside
    exact verified15 m inside
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all a (List.mem_range.mpr mv.left))
    b (List.mem_range.mpr mv.right)
  obtain ⟨entry,h|h⟩ := through fam mv ok
  · exact ⟨s,c,r,i,j,k,_,entry,low,h⟩
  exact ⟨s,c,r,j,i,k,_,entry,low,h⟩

theorem gone (test : Excluded n) (G : F59) : ¬Source G n := by
  intro h
  obtain ⟨s,c,r,i,j,k,z,entry,low,actual⟩ := coverage h
  exact test z entry G s c r i j k low actual

theorem first (test : Excluded 16) : NoMark 59 16 := noMark (gone test)

theorem second (test : Excluded 15) (G : F59) : ¬G.CrossAt 15 G.Rich :=
  fun h => gone test G (rich h)

end Schur.Join.Marked

namespace Schur
open Join

theorem fromFiveLists
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : Marked.Excluded 16) (p : Contact.Absent) (x : Marked.Excluded 15)
    (five : Orbit.Excluded 5) (four : Orbit.Excluded 4)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork) :
    Bound 4 58 :=
  fromContacts m15 m16 (Marked.first nm) p (Marked.second x) five four one two large weighted

theorem schurFromFiveLists
    (m15 : MixedSideForbidden 15) (m16 : MixedSideForbidden 16)
    (nm : Marked.Excluded 16) (p : Contact.Absent) (x : Marked.Excluded 15)
    (five : Orbit.Excluded 5) (four : Orbit.Excluded 4)
    (one : ∀ G : F59, ¬G.WideOne) (two : ∀ G : F59, ¬G.ExactTwo)
    (large : ∀ G : F59, ¬G.HeavyFork) (weighted : ∀ G : F59, ¬G.WeightedFork)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromFiveLists m15 m16 nm p x five four one two large weighted) ok

end Schur
