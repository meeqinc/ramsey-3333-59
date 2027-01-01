import TwinPlace

/-! One common list of labelled chart pairs for three finite rectangle
tests. A row or column property is evaluated at the same centre as
the charts; no particular ordering of the two spare colours is assumed. -/
namespace Schur.Join.Twin
open Dense
variable {G : F59} {c i j k r x y : Nat}

abbrev Requirement := F59 → Nat → Nat → Nat → Prop

def Wide (G : F59) (c i r : Nat) : Prop :=
  (∀ x ∈ G.N r c, G.Meets x c ∧ (G.width c i r x = 4 ∨ G.width c i r x = 5)) ∧
  (∀ y ∈ G.N r i, G.Meets y c) ∧
  (∃ h ∈ G.N r c, ∀ x ∈ (G.N r c).erase h, G.width c i r x = 5) ∧
  ∃ e : Nat → Nat, total (G.N r c) e ≤ 7 ∧
    ∀ x ∈ G.N r c, e x = 0 → G.width c i r x = 5 ∧ G.OtherFourteen c x

def Exact (G : F59) (c i r : Nat) : Prop :=
  G.HighBox c i r ∧
  (∃ h ∈ G.N r c, ∃ k ∈ (G.N r c).erase h,
    G.width c i r h = 4 ∧ G.width c i r k = 4 ∧
    ∀ x ∈ ((G.N r c).erase h).erase k, G.width c i r x = 5) ∧
  ∀ x ∈ G.N r c, G.OtherFourteen c x

def Weighted (G : F59) (c i r : Nat) : Prop :=
  (∀ x ∈ G.N r c, G.Meets x c ∧ (G.Solo x c ∨ G.Meets x i)) ∧
  (∀ y ∈ G.N r i, G.Meets y c ∧ (G.Solo y c ∨ G.d y i = 15)) ∧
  FourOrTwo G.E (G.lowSet i) c i r ∧ G.StrongRow c i r

def Exclude (Q : Requirement) : Prop :=
  ∀ y x, (y,x) ∈ rectangles → ∀ G : F59, ∀ c i j k r f g,
    Both G c i j k r y x f g → ¬ Q G c i r

theorem Exclude.atCenter {Q : Requirement} (check : Exclude Q) (rv : r ∈ G.V)
    (cp : c ∈ G.P) (ip : i ∈ G.P.erase c) (s : G.Solo r c) : ¬ Q G c i r := by
  obtain ⟨j,k,y,x,z,f,g,p⟩ := obtainBoth rv cp ip s
  exact check y x z G c i j k r f g p

theorem wideGone (check : Exclude Wide) (G : F59) : ¬G.WideOne := by
  rintro ⟨c,cp,i,ip,r,rv,s,q⟩
  exact check.atCenter rv cp ip s q

theorem twoGone (check : Exclude Exact) (G : F59) : ¬G.ExactTwo := by
  rintro ⟨c,i,r,b,q⟩
  exact check.atCenter b.rv b.cp b.ip b.solo ⟨b,q⟩

theorem forkGone (check : Exclude Weighted) (G : F59) : ¬G.WeightedFork := by
  rintro ⟨c,cp,i,ip,ne,r,rv,s,q⟩
  exact check.atCenter rv cp ((List.mem_erase_of_ne (Ne.symm ne)).mpr ip) s q
end Schur.Join.Twin
