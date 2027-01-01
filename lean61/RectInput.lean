import RectOrder
import ClanFinal

/-! The last three rectangle tests now need only be made on ordered
instances. The order, second index, and use of the stronger condition
may be chosen independently for each chart pair. -/
namespace Schur.Join.Rect.Reorder
open Board Sixteen Fourteen Profile
variable {F : Edges} {w : Flag} {t u a : Nat} {r : Ranking} {strong : Bool}

def ByHoles (R : Family) : Prop :=
  ∀ y t, (y,t) ∈ Twin.rectangles → ∃ r : Ranking, ∃ a < 16,
    ∀ E s, Instance R t (named y) E s → First r (named y) E s → Second r t a E s → False

theorem holes {R : Family} (d : Stable R) {Q : Edges → Prop}
    (tag : ∀ {F}, Q F → ∃ s, R F s) (v : ByHoles R) : Tests Q := by
  intro y t h E p c z
  obtain ⟨w,b⟩ := tag z
  obtain ⟨r,a,ha,stop⟩ := v y t h
  obtain ⟨A,s,i,j,k⟩ := select d (chartType h) ⟨p,c,b⟩ r (fun k => k a) (fun A => atSite r A a)
  exact stop A s i j (bySite ha k)

def Bands (strong : Bool) (r : Ranking) (F : Edges) :=
  4 ≤ weight F 0 ∧
  (strong = false → ∀ four, Ordered r F four → Bottom r F (atSite r F 0)) ∧
  (strong = true → ∀ four light, Strong r F four light →
    ((atSite r F 0 < light ∧ Bottom r F (atSite r F 0)) ∨
    (light ≤ atSite r F 0 ∧ Bottom r F light ∧ rowCount F 0 = 5 ∧
      weight F 0 = 4 ∧ Big F 31 (row 0) 1)))

theorem bands (c : Common F) (q : FamilyFor strong F w) (z : First r u F w) :
    Bands strong r F := by
  cases strong
  · have d := basicBounds q z
    exact ⟨d.1,fun _ => d.2,by simp⟩
  have d := strongBounds c q z
  exact ⟨d.1,by simp,fun _ => d.2⟩

structure Positioned (strong : Bool) (r : Ranking) (t u a : Nat) (F : Edges) (w : Flag) : Prop where
  inst : Instance (FamilyFor strong) t u F w
  first : First r u F w
  bounds : Bands strong r F
  profiles : ∀ i < 16, Big F 31 (row i) 1 → labels F t i ∈ emitList u (supportOnes F i)
  rooted : useStar strong F = true → Big F 31 (row 0) 1 ∧ LeastLabels t F
  plain : useStar strong F = false → Second r t a F (fun _ => True)

def ByWeights : Prop :=
  ∀ y t, (y,t) ∈ Twin.rectangles → ∃ strong : Bool, ∃ r : Ranking, ∃ a < 16,
    ∀ E s, Positioned strong r t (named y) a E s → False

theorem split (v : ByWeights) : Tests Weights := by
  intro y t h E p c z
  obtain ⟨strong,r,a,ha,stop⟩ := v y t h
  obtain ⟨w,b⟩ := chooseFamily strong z
  obtain ⟨A,s,i,j,k⟩ := selectTie (adaptive strong) (chartType h)
    ⟨p,c,b⟩ r 5 (byStar strong t a r)
  exact stop A s ⟨i,j,bands i.shared i.result j,fun _ hl => compiled i.grid (chartType h) hl,
    fun o => ⟨firstHigh i.result j o,starTie (chartType h) k o⟩,rowTie ha k⟩

end Schur.Join.Rect.Reorder

namespace Schur
open Join Source Rect Reorder
theorem fromTenOrderedInputs
    (m15 : MixedTest 15) (m16 : MixedTest 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (a : ByHoles One) (b : ByHoles Two) (d : ByWeights) : Bound 4 58 :=
  fromTenInputs m15 m16 nm p x five four (holes one fromOne a)
    (holes two fromTwo b) (Reorder.split d)

theorem schurFromTenOrderedInputs
    (m15 : MixedTest 15) (m16 : MixedTest 16)
    (nm : CheckedMarked 16) (p : CheckedSolo) (x : CheckedMarked 15)
    (five : CheckedFive) (four : CheckedFour)
    (a : ByHoles One) (b : ByHoles Two) (d : ByWeights)
    {c : Nat → Nat} {N : Nat} (ok : Valid c 7 N) : N ≤ 12222 :=
  schurAfter59 (fromTenOrderedInputs m15 m16 nm p x five four a b d) ok
end Schur
