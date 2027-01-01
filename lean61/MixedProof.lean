import MixedMask

/-! The local assumptions on the mixed charts imply conditions checked
by looking up pairs, sets of at most five signatures, and partial
neighbourhoods. No embedding of a full 14-vertex neighbourhood is a
premise of the resulting test. -/
namespace Schur.Join.Rect.Half
open Sixteen Fourteen Board Reorder Slots
variable {F : Edges} {n t u a b i j x y : Nat} {C D : List Nat}

def smaller (F : Edges) (n t u a : Nat) :=
  ∀ C D, Selection F t n a C D → C.length=5 →
  (∀ i ∈ D, ∀ j ∈ D, i≠j →
    ∃ k < 651, ∃ S ∈ pin (named k) u C, pairKey (rowSig F C i) (rowSig F C j) (xInk t i j)
      ∈ pairKeys (named k) S) ∧
  (3 ≤ D.length → D.length ≤ 5 →
    ∃ k < 651, ∃ S ∈ pin (named k) u C,
      (D.length,shape (xInk t) (rowSig F C) D) ∈ manyKeys (named k) S)

def partialRow (F : Edges) (n a : Nat) :=
  ∀ D : List Nat, D ⊆ nbr F (List.range (size 15 n)) (row a) 1 → D.Nodup →
    (∀ j ∈ D, ∀ c ∈ (List.range 4).erase 1, deg F D c j ≤ 5) ∧
    (acrossRow F 15 n a 0=4 ∨ 15 ≤ D.length → ∀ z∈D, RootFit F D 1 z)

def partialColumn (F : Edges) (n b : Nat) :=
  (∀ D : List Nat, D.Nodup → (∀ i∈D, i<15) →
    (∀ i∈D, F (row i) (col 15 b)=1) → D.length ≤ 5) ∧
  ∀ A : List Nat, A ⊆ nbr F (List.range (size 15 n)) (col 15 b) 0 →
    ∀ z∈A, RootFit F A 0 z

structure Packed (F : Edges) (n t u : Nat) : Prop where
  frame : Base F 15 n t u
  count : ∀ i < 15, acrossRow F 15 n i 0=4 ∨ acrossRow F 15 n i 0=5
  rows : ∀ a<15, ∃ v ∈ words n u, v.size=n ∧ ∀ j<n, letter v j = F (row a) (col 15 j)
  link : ∀ a<15, ∀ b<15, a≠b → Slots.Link n u (xInk t a b)
      (Slots.word F 15 a) (Slots.word F 15 b)
  directed : ∀ a<15, ∀ b<15, b≠a → xInk t a b = 1 →
    let j := kind (role t a b) (role t b a)
    j < 7 ∧ (mask (value F n u a b) (value F n u b a)).testBit j = true
  low : ∀ a<15, smaller F n t u a
  side : ∀ a<15, partialRow F n a
  other : ∀ b<n, partialColumn F n b

theorem asPacked (p : Grid F n t u) (x : t=U ∨ t=T) : Packed F n t u := by
  refine ⟨p.chart,fun _ hi => (p.lines _ hi).1,fun _ h => p.list h,
    fun _ h _ k d => pairLaw p.chart h k d p.columns,
    fun _ h _ k d => seven p x h k d,?_,?_,?_⟩
  · intro a ha C D s _
    exact ⟨fun _ hi _ hj d => pair s p ha hi hj d,many s p ha⟩
  · intro a ha D sub nd
    exact ⟨fun _ hj _ hc => partialFive p.chart.good (rowLt ha n) sub nd hj hc,
      rowProject p ha sub nd⟩
  intro b hb
  exact ⟨fun _ h k e => columnLimit p hb h k e,fun _ h => rooted (p.columns _ hb) h⟩

def Check (n : Nat) := ∀ t u, (t,u) ∈ Mixed.pairs → ∃ r : Ranking, ∃ a < 15,
  ∀ E, Packed E n t u → Least r E n u a → False

theorem necessity (z : Check n) : Reps n := by
  intro t u l
  obtain ⟨r,a,ha,d⟩ := z t u l
  have x : t=U ∨ t=T := by
    simp [Mixed.pairs] at l
    rcases l with q|q|q|q
    · exact .inl q.1
    · exact .inl q.1
    · exact .inr q.1
    · exact .inr q.1
  exact ⟨r,a,ha,fun _ p => d _ (asPacked p x)⟩

end Schur.Join.Rect.Half
