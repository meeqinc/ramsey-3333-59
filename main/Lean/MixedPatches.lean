import SmallInject

/-! Mixed rectangles using direct tests on small induced subgraphs. The test may forget edges or stop after an exposed subgraph. For a short row or a large exposed set it can pin one point at the origin. -/
namespace Schur.Join.Rect.Patch
open Sixteen Fourteen Board Slots Pentagon Half Reorder
variable {F C : Edges} {n t u c a b z : Nat} {D : List Nat}

def requirement (F : Edges) (n a : Nat) :=
  ∀ D : List Nat, D.Nodup → D ⊆ nbr F (List.range (size 15 n)) (row a) 1 →
    (∀ i∈D, ∀ v∈(List.range 4).erase 1, deg F D v i ≤ 5) ∧
    ∀ C : Edges, Observed C F D 1 →
      (D.length ≤ 14 → small C D = true) ∧
      (acrossRow F 15 n a 0 = 4 ∨ 15 ≤ D.length → ∀ z∈D, root C D z = true)

def columnRule (F : Edges) (n b : Nat) :=
  (∀ D : List Nat, D.Nodup → (∀ a∈D,a<15) →
    (∀ a∈D, F (row a) (col 15 b) = 1) → D.length ≤ 5) ∧
  ∀ D : List Nat, D.Nodup → D ⊆ nbr F (List.range (size 15 n)) (col 15 b) 0 →
    ∀ C : Edges, Observed C F D 0 → ∀ z∈D, root C D z = true

structure Problem (F : Edges) (n t u : Nat) : Prop where
  frame : Base F 15 n t u
  count : ∀ i < 15, acrossRow F 15 n i 0=4 ∨ acrossRow F 15 n i 0=5
  wordsAt : ∀ a<15, ∃ v ∈ words n u, v.size=n ∧ ∀ j<n, letter v j = F (row a) (col 15 j)
  follows : ∀ a<15, ∀ b<15, a≠b → Link n u (xInk t a b)
      (Slots.word F 15 a) (Slots.word F 15 b)
  directed : ∀ a<15, ∀ b<15, b≠a → xInk t a b = 1 →
    let j := kind (role t a b) (role t b a)
    j < 7 ∧ (Half.mask (value F n u a b) (value F n u b a)).testBit j = true
  rowTest : ∀ a<15, requirement F n a
  colTest : ∀ b<n, columnRule F n b

theorem lengthCap {m : Nat} (p : Encoding.OK m F) (hz : z < m) (hc : c<4)
    (nd : D.Nodup) (h : D ⊆ nbr F (List.range m) z c) : D.length ≤ 16 := by
  refine Nat.le_trans (nd.length_le_of_subset h) ?_
  exact three (p.neighbors (List.mem_range.mpr hz) c)
    (by rw [List.length_erase_of_mem (List.mem_range.mpr hc)];rfl)

theorem conditions (p : Grid F n t u) (x : t=U ∨ t=T) : Problem F n t u := by
  refine ⟨p.chart,fun _ hi => (p.lines _ hi).1,fun _ hi => p.list hi,
    fun _ h _ k d => pairLaw p.chart h k d p.columns,
    fun _ h _ k d => seven p x h k d,?_,?_⟩
  · intro i hi L nd sub
    refine ⟨fun _ hj _ hc => partialFive p.chart.good (rowLt hi n) sub nd hj hc,?_⟩
    intro R o
    constructor
    · intro len
      obtain ⟨j,hj,m⟩ := (p.lines _ hi).2.2.2.1 L nd sub len
      exact List.any_eq_true.mpr ⟨j,List.mem_range.mpr hj,relaxed m nd o⟩
    exact fun b z hz => pinned (rowProject p hi sub nd b z hz) nd o
  intro j hj
  exact ⟨fun _ nd v h => columnLimit p hj nd v h,fun _ nd v _ o z hz =>
    pinned (rooted (p.columns _ hj) v z hz) nd o⟩

def Excluded (n : Nat) := ∀ t u, (t,u) ∈ Mixed.pairs → ∃ r : Ranking, ∃ a < 15,
  ∀ F, Problem F n t u → Least r F n u a → False

theorem enough (h : Excluded n) : Reps n := by
  intro t u m
  obtain ⟨r,a,ha,f⟩ := h t u m
  have b : t=U ∨ t=T := by
    simp [Mixed.pairs] at m
    rcases m with e|e|e|e
    · exact .inl e.1
    · exact .inl e.1
    · exact .inr e.1
    exact .inr e.1
  exact ⟨r,a,ha,fun _ p => f _ (conditions p b)⟩

end Schur.Join.Rect.Patch
